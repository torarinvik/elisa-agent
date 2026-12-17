module JournalLayout:
    private:
        def byte_end(encoded_end: i64, key_end: i64) -> i64:
            encoded_end if key_end == -1 else key_end

    public:
        def page_bounds(pages: view[i64], page: usize) -> (first: i64, split: i64, stop: i64, keyed: bool) can[Abort.Panic]:
            if page >= pages.len / 3:
                panic("journal page outside the row table")
            first: i64 = byte_end(pages[3 * page - 2], pages[3 * page - 1]) if page > 0 else 0
            split: i64 = pages[3 * page + 1]
            key_end: i64 = pages[3 * page + 2]
            (first, split, byte_end(split, key_end), key_end != -1)

        # Frame rows carry (clock, group end). Group rows carry (name index,
        # expiry flag, cutoff, page end). Page rows carry (address, encoded
        # end, key end). A key end of -1 encodes SQL NULL. The other ends are
        # exclusive, in a single contiguous payload. Input views are borrowed.
        def valid(name_count: usize, frames: view[i64], groups: view[i64], pages: view[i64], payload: view[u8]) -> bool can[Abort.Panic]:
            return false if frames.len % 2 != 0 or groups.len % 4 != 0 or pages.len % 3 != 0
            return false if (frames[frames.len - 1] if frames.len > 0 else 0) != groups.len.i64() / 4
            return false if (groups[groups.len - 1] if groups.len > 0 else 0) != pages.len.i64() / 3
            for index in 0..<(frames.len.i64() / 2):
                return false if frames[2 * index + 1] < (frames[2 * index - 1] if index > 0 else 0)
            for index in 0..<(groups.len.i64() / 4):
                return false if groups[4 * index] < 0 or groups[4 * index] >= name_count
                return false if groups[4 * index + 1] != 0 and groups[4 * index + 1] != 1
                return false if groups[4 * index + 3] < (groups[4 * index - 1] if index > 0 else 0)
            consumed: i64 =
                for page in 0..<(pages.len.i64() / 3) |previous: mutable i64 = 0| -> previous:
                    previous <-
                        split: i64 = pages[3 * page + 1]
                        key_end: i64 = pages[3 * page + 2]
                        return false if split < previous or (key_end != -1 and key_end < split)
                        byte_end(split, key_end)
            consumed == payload.len.i64()

        def valid_steps(start: i64, name_count: usize, limits: view[i64], sizes: view[i64], payload: view[u8]) -> bool can[Abort.Panic]:
            return false if start < 0 or name_count == 0 or name_count != limits.len
            return false if sizes.len % 2 != 0 or sizes.len / 2 % name_count != 0
            return false if sizes.len.i64() / 2 / name_count.i64() > 9223372036854775807 - start
            return false if any limit in limits where limit < 0
            remaining: i64 =
                for index in 0..<(sizes.len.i64() / 2) |room: mutable i64 = payload.len.i64()| -> room:
                    room <-
                        size: i64 = sizes[2 * index]
                        key: i64 = sizes[2 * index + 1]
                        return false if size < -1 or key < -1 or (size == -1 and key != -1)
                        if size == -1:
                            room
                        else:
                            return false if size > room or key > room - size
                            room - size - (key if key >= 0 else 0)
            remaining == 0
