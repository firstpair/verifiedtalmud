import VerifiedTalmud.Catalog
/-! 53b:1. Use a common time scale and the sequential reading. The later interval has positive duration. Assume continuous examination from before both candidate starts. In the nested reading Yosei’s twilight ends with Yehuda’s. -/
namespace Talmud.TwoPlacementsOfYoseisTwilight
open Catalog

def words : List String := ["והדר", "חייל", "בין", "השמשות", "דר'", "יוסי", "והאי", "תנא", "סבר", "בין", "השמשות", "דר'", "יוסי", "מישך", "שייך", "בדר'", "יהודה"]

abbrev authorities := («rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»)
abbrev covered (inside : Bool) (finish span : Nat) := (if inside then finish else finish + span) ≤ finish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["דר'", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["בדר'", "יהודה"]) else
  false

theorem textualCase (s t : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["והדר", "חייל", "בין", "השמשות", "דר'", "יוסי"]) ∧
    (authorities.1 = «rabbi-yose-b-chalafta» ∧ (0 < s → ¬ covered false t s)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · simp [covered] <;> omega

theorem consequence (s t : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 8 = ["בין", "השמשות", "דר'", "יוסי", "מישך", "שייך", "בדר'", "יהודה"]) ∧
    (authorities.2 = «rabbi-yehudah-b-ilai» ∧ ((covered true t s ∧ ¬ covered false t s) ↔ 0 < s)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · simp [covered] <;> omega

end Talmud.TwoPlacementsOfYoseisTwilight
