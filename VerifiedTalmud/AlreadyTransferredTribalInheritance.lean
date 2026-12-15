import VerifiedTalmud.Catalog
/-! 112a:10–11. Use tribe identifiers and count a shift exactly when the two affiliations differ. Compare the suggested defense with Abaye’s continuing concern while the woman holds the land. -/
namespace Talmud.AlreadyTransferredTribalInheritance
open Catalog

def paragraph10 : List String := ["אמר", "אביי", "סוף", "סוף", "הא", "קא", "מתעקרא", "נחלה", "משבטא", "דאימא", "לשבטא", "דאבא"]
def paragraph11 : List String := ["וממאי", "ודלמא", "שאני", "התם", "שכבר", "הוסבה", "א\"ל", "שכבר", "הוסבה", "לא", "אמרינן"]

def words : List String := paragraph10 ++ paragraph11
abbrev displaced (mother father : Nat) := mother ≠ father
abbrev concern (priorExcuses : Bool) (mother father : Nat) := displaced mother father ∧ priorExcuses = false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (m f : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 12 = ["אמר", "אביי", "סוף", "סוף", "הא", "קא", "מתעקרא", "נחלה", "משבטא", "דאימא", "לשבטא", "דאבא"]) ∧
    (¬ displaced m f ↔ m = f) := by
  refine ⟨by decide, ?_⟩
  simp [displaced]

theorem consequence (m f : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 5 = ["ודלמא", "שאני", "התם", "שכבר", "הוסבה"] ∧
     (words.drop 19).take 4 = ["שכבר", "הוסבה", "לא", "אמרינן"]) ∧
    ((concern false m f ∧ ¬ concern true m f) ↔ m ≠ f) := by
  refine ⟨by decide, ?_⟩
  simp [concern, displaced]

end Talmud.AlreadyTransferredTribalInheritance
