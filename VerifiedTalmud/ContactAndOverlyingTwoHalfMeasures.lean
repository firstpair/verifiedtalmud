import VerifiedTalmud.Catalog
/-! 125a:17–19. Keep the two attributions alternative. Count half-olive units in either direction of overlying. Assume independent thresholds under separate categories. Test the inference before the following objection. -/
namespace Talmud.ContactAndOverlyingTwoHalfMeasures
open Catalog

def paragraph17 : List String := ["א\"ר", "אבין", "ואיתימא", "ר'", "יוסי", "בר", "אבין", "אף", "אנן", "נמי", "תנינא", "הנוגע", "בכחצי", "זית", "ומאהיל", "על", "חצי", "זית", "או", "חצי", "זית", "מאהיל", "עליו", "טמא"]
def paragraph18 : List String := ["אי", "אמרת", "בשלמא", "חד", "שמא", "הוא", "משו\"ה", "מצטרף"]
def paragraph19 : List String := ["אלא", "אי", "אמרת", "תרי", "שמי", "נינהו", "מי", "מצטרף", "והתנן", "זה", "הכלל", "כל", "שהוא", "משם", "אחד", "מצטרף", "וטמא", "משני", "שמות", "טהור"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev reaches (common : Bool) (touch over : Nat) := if common then 2 ≤ touch + over else 2 ≤ touch ∨ 2 ≤ over

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 1).take 1 = ["אבין"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 3).take 4 = ["ר'", "יוסי", "בר", "אבין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 0).take 7 = ["א\"ר", "אבין", "ואיתימא", "ר'", "יוסי", "בר", "אבין"] ∧
     (words.drop 11).take 13 = ["הנוגע", "בכחצי", "זית", "ומאהיל", "על", "חצי", "זית", "או", "חצי", "זית", "מאהיל", "עליו", "טמא"]) ∧
    (reaches c 1 1 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 43).take 9 = ["כל", "שהוא", "משם", "אחד", "מצטרף", "וטמא", "משני", "שמות", "טהור"]) ∧
    ((reaches true a b ∧ ¬ reaches false a b) ↔ a = 1 ∧ b = 1) := by
  refine ⟨by decide, ?_⟩
  simp [reaches] <;> omega

end Talmud.ContactAndOverlyingTwoHalfMeasures
