import VerifiedTalmud.Catalog
/-! 106b:5–6. The flags mark that he is a thief and that he swore falsely. A thief pays double without an oath; the bailee who claims theft pays only with an oath. The flags mark that the derivation is a juxtaposition and that there is an objection. An objection refutes only a derivation that is not a juxtaposition. -/
namespace Talmud.FalseClaimOfTheftByJuxtaposition
open Catalog

def paragraph5 : List String := ["מה", "לגנב", "שכן", "משלם", "תשלומי", "כפל", "שלא", "בשבועה", "תאמר", "בטוען", "טענת", "גנב", "שאין", "משלם", "תשלומי", "כפל", "אלא", "בשבועה"]
def paragraph6 : List String := ["אמרי", "היקישא", "היא", "ואין", "משיבין", "על", "היקישא"]

def words : List String := paragraph5 ++ paragraph6
abbrev paysDouble (thief swore : Bool) : Bool := thief || swore
abbrev refutable (isHekesh hasObjection : Bool) : Bool := !isHekesh && hasObjection

theorem textualCase (t s : Bool) :
    ((words.drop 6).take 2 = ["שלא", "בשבועה"]) ∧
    (paysDouble t s = true ↔ t = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (h o : Bool) :
    ((words.drop 19).take 6 = ["היקישא", "היא", "ואין", "משיבין", "על", "היקישא"]) ∧
    (refutable h o = true ↔ h = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.FalseClaimOfTheftByJuxtaposition
