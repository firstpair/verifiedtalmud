import VerifiedTalmud.Catalog
/-! 36b:11–12. Codes: 1 menstruant, 2 maidservant, 3 gentile woman, 4 married woman, 5 prostitute. Rav Dimi gives four prohibitions, nun shin gimmel alef. Ravin also counts four, nun shin gimmel zayin, replacing the married woman by the prostitute; three of the four agree. -/
namespace Talmud.FourProhibitionsOfTheHasmoneanCourt
open Catalog

def paragraph11 : List String := ["[דכי", "אתא", "רב", "דימי", "אמר", "ב\"ד", "של", "חשמונאי", "גזרו]", "ישראל", "הבא", "על", "העובדת", "כוכבים", "חייב", "משום", "נשג\"א"]
def paragraph12 : List String := ["כי", "אתא", "רבין", "אמר", "משום", "נשג\"ז"]

def words : List String := paragraph11 ++ paragraph12
abbrev dimiList : List Nat := [1, 2, 3, 4]
abbrev ravinList : List Nat := [1, 2, 3, 5]
abbrev shared (a b : List Nat) : Nat := (a.filter (fun x => b.contains x)).length

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 3 = ["רב", "דימי", "אמר"]) else
  if p = «ravin» then decide ((words.drop 18).take 3 = ["אתא", "רבין", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 9).take 7 = ["ישראל", "הבא", "על", "העובדת", "כוכבים", "חייב", "משום"]) ∧
    (dimiList.length = 4 ∧ dimiList.contains 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 17).take 5 = ["כי", "אתא", "רבין", "אמר", "משום"]) ∧
    (ravinList.length = 4 ∧ shared dimiList ravinList = 3 ∧ ravinList.contains 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourProhibitionsOfTheHasmoneanCourt
