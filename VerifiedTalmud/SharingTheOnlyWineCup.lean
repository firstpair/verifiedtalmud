import VerifiedTalmud.Catalog
/-! 106a:1. Compare one shared cup with one cup per sanctification. This calculation does not extend permission beyond scarcity. Model the combined account as feasibility plus fire first under Rabbi Yehuda’s explanation of Beit Shammai. The order is an independent premise. -/
namespace Talmud.SharingTheOnlyWineCup
open Catalog

def words : List String := ["ושמע", "מינה", "אומר", "ב'", "קדושות", "על", "כוס", "אחד", "וש\"מ", "ב\"ש", "היא", "ואליבא", "דרבי", "יהודה"]

abbrev cups (shared : Bool) : Nat := if shared then 1 else 2
abbrev fits (shared : Bool) (stock : Nat) := cups shared ≤ stock

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["אומר", "ב'", "קדושות", "על", "כוס", "אחד"]) ∧
    ((fits true n ∧ ¬ fits false n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold fits cups; simp; omega

theorem consequence (fireFirst : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["וש\"מ", "ב\"ש", "היא", "ואליבא", "דרבי", "יהודה"]) ∧
    ((fits true 1 ∧ fireFirst = true) ↔ fireFirst = true) := by
  refine ⟨by decide, ?_⟩
  cases fireFirst <;> decide

end Talmud.SharingTheOnlyWineCup
