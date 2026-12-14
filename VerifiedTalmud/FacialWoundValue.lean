import VerifiedTalmud.Catalog
/-! 88a:1–2. The flag records that the wound lowered her monetary value. In this model a wound lowers her value exactly when it is on the face, his example. -/
namespace Talmud.FacialWoundValue
open Catalog

def paragraph1 : List String := ["דאפחתה", "מכספה", "אבל", "פציעה", "דלא", "אפחתה", "מכספה", "לא", "קמיבעיא", "ליה"]
def paragraph2 : List String := ["א\"ר", "יוסי", "בר", "חנינא", "שפצעה", "בפניה", "ואפחתה", "מכספה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev asked (reducesValue : Bool) := reducesValue
abbrev reduces (onFace : Bool) := onFace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 11).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 10 = ["דאפחתה", "מכספה", "אבל", "פציעה", "דלא", "אפחתה", "מכספה", "לא", "קמיבעיא", "ליה"]) ∧
    (asked r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 14).take 4 = ["שפצעה", "בפניה", "ואפחתה", "מכספה:"]) ∧
    (asked (reduces f) = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FacialWoundValue
