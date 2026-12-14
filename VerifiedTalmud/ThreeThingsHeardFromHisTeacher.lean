import VerifiedTalmud.Catalog
/-! 23a:8–9. Even a garden of a beit kor, thirty times a beit se’a. The Hebrew says he heard it from רבי אלעזר; the English reads Rabbi Eliezer. Rabbi Elai is taken as the Tanna Rabbi Il’ai, the catalog’s רבי עילאי (1). The first flag marks a resident who forgot to join the eiruv and the second carrying for that resident. Carrying for him is forbidden; for the others it is permitted. -/
namespace Talmud.ThreeThingsHeardFromHisTeacher
open Catalog

def paragraph8 : List String := ["אמר", "רבי", "אלעאי", "שמעתי", "מרבי", "אלעזר", "ואפילו", "היא", "כבית", "כור"]
def paragraph9 : List String := ["וכן", "שמעתי", "ממנו", "אנשי", "חצר", "ששכח", "אחד", "מהן", "ולא", "עירב", "ביתו", "אסור", "מלהכניס", "ולהוציא", "לו", "אבל", "להם", "מותר"]

def words : List String := paragraph8 ++ paragraph9
abbrev seahs (kors : Nat) : Nat := 30 * kors
abbrev mayCarryForHim (forgotEiruv isThatResident : Bool) := !(forgotEiruv && isThatResident)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אלעאי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 6).take 4 = ["ואפילו", "היא", "כבית", "כור"]) ∧
    (seahs 1 = 30 ∧ seahs (k + 1) = seahs k + 30) := by
  refine ⟨by decide, ?_⟩
  unfold seahs
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 21).take 7 = ["אסור", "מלהכניס", "ולהוציא", "לו", "אבל", "להם", "מותר"]) ∧
    (mayCarryForHim true true = false ∧ mayCarryForHim true false = true ∧ mayCarryForHim false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThreeThingsHeardFromHisTeacher
