import VerifiedTalmud.Catalog
/-! 43b:4–6. The first day would obscure the independent role of the willow. Model the stated choice of the other endpoint. Test the stated local obstacle in isolation. Certainty alone does not settle the subsequent discussion. -/
namespace Talmud.WillowAndTheChoiceOfDay
open Catalog

def paragraph4 : List String := ["אי", "הכי", "כל", "יומא", "נמי", "לידחי", "אתי", "לפקפוקי", "בלולב", "ולידחי", "ביום", "טוב", "ראשון", "לא", "מוכחא", "מלתא", "אמרי", "לולב", "הוא", "דקא", "דחי"]
def paragraph5 : List String := ["ולידחי", "בחד", "מהנך", "כיון", "דקא", "מפקת", "לה", "מראשון", "אוקמה", "אשביעי"]
def paragraph6 : List String := ["אי", "הכי", "האידנא", "נמי", "לידחי", "אנן", "לא", "ידעינן", "בקיבועא", "דירחא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev selected (d : Nat) : Prop := d = 7
abbrev localOverride (d : Nat) (certain : Bool) : Prop := selected d ∧ certain = true

theorem textualCase (d : Nat) :
    ((words.drop 16).take 5 = ["אמרי", "לולב", "הוא", "דקא", "דחי"] ∧
     (words.drop 24).take 7 = ["כיון", "דקא", "מפקת", "לה", "מראשון", "אוקמה", "אשביעי"]) ∧
    ((d = 1 ∨ d = 7) ∧ d ≠ 1 ↔ selected d) := by
  refine ⟨by decide, ?_⟩
  unfold selected
  omega

theorem consequence (d : Nat) :
    ((words.drop 33).take 8 = ["האידנא", "נמי", "לידחי", "אנן", "לא", "ידעינן", "בקיבועא", "דירחא"]) ∧
    (¬ localOverride d false) := by
  refine ⟨by decide, ?_⟩
  simp [localOverride]

end Talmud.WillowAndTheChoiceOfDay
