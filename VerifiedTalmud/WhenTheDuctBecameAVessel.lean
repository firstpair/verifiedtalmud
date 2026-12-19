import VerifiedTalmud.Catalog
/-! 66b:3. Use discrete instants of hollowing and attachment. Once hollowed the duct has the relevant shape. The answer requires an interval before attachment, even if only one step. In the rabbinic drawn-water discussion compare two histories ending with a hollow fixed duct. Only hollowing first triggers this distinction. -/
namespace Talmud.WhenTheDuctBecameAVessel
open Catalog

def words : List String := ["אי", "הכי", "אפילו", "חקקו", "ולבסוף", "קבעו", "נמי", "שאני", "התם", "דאיכא", "תורת", "כלי", "עליו", "בתלוש"]

def context66bp2 : List String := ["לעולם", "רבנן", "היא", "ושאני", "שאיבה", "דרבנן"]
def onceDetached (hollow attach : Nat) := ∃ instant : Nat, hollow ≤ instant ∧ instant < attach

theorem textualCase (h a : Nat) :
    ((words.drop 2).take 5 = ["אפילו", "חקקו", "ולבסוף", "קבעו", "נמי"] ∧
     (words.drop 9).take 5 = ["דאיכא", "תורת", "כלי", "עליו", "בתלוש"]) ∧
    (onceDetached h a ↔ h < a) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨i, hi, ia⟩
    omega
  · exact fun lt => ⟨h, Nat.le_refl h, lt⟩

theorem consequence (t : Nat) :
    ((words.drop 7).take 7 = ["שאני", "התם", "דאיכא", "תורת", "כלי", "עליו", "בתלוש"]) ∧
    (((context66bp2.drop 3).take 3 = ["ושאני", "שאיבה", "דרבנן"]) ∧ (¬ onceDetached (t+1) t ∧ onceDetached t (t+1))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨i, hi, ia⟩
    omega
  · exact ⟨t, Nat.le_refl t, by omega⟩

end Talmud.WhenTheDuctBecameAVessel
