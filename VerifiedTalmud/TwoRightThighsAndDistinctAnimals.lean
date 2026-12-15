import VerifiedTalmud.Catalog
/-! 91a:10. Allow one right thigh per animal and compare with a count allowing both sides. Use a target of two. Use the aligned interpretation of Rabbi Yehuda’s restriction. The minimum is a consequence of the side assignment. -/
namespace Talmud.TwoRightThighsAndDistinctAnimals
open Catalog

def words : List String := ["מדקאמר", "מב'", "ירכות", "מב'", "בהמות", "פשיטא", "דתרוייהו", "לאיסורא", "ולרבי", "יהודה", "איצטריך", "ש\"מ", "מיפשט", "פשיטא", "ליה", "ש\"מ"]

abbrev rightCapacity (animals : Nat) := animals
abbrev bothSides (animals : Nat) := 2 * animals

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["ולרבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["מדקאמר", "מב'", "ירכות", "מב'", "בהמות"]) ∧
    (2 ≤ bothSides n ∧ rightCapacity n < 2 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold bothSides rightCapacity; omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["פשיטא", "דתרוייהו", "לאיסורא", "ולרבי", "יהודה", "איצטריך"]) ∧
    (2 ≤ rightCapacity n ↔ 1 < n) := by
  refine ⟨by decide, ?_⟩
  unfold rightCapacity; omega

end Talmud.TwoRightThighsAndDistinctAnimals
