import VerifiedTalmud.Catalog
/-! 51a:6. Distinguish the interference reported by Rabba bar bar Hana in Rabbi Yohanan’s name from impurity through bodily attachment. Within the three listed exceptions, test the difference between attached and detached states. -/
namespace Talmud.BuriedClippingsAndAttachedHair
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "גזז", "שערו", "וקברו", "עמו", "נעשה", "לו", "גלגלין", "תנן", "התם", "כל", "שבמת", "טמא", "חוץ", "מן", "השינים", "והשער", "והצפורן", "ובשעת", "חיבורן", "כולן", "טמאין"]

inductive Part where | teeth | hair | nails deriving DecidableEq
abbrev attachedRule (attached : Bool) (p : Part) := attached = true ∧ p ∈ [Part.teeth, .hair, .nails]
abbrev interferes (cut buriedWithBody : Bool) := cut && buriedWithBody

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["גזז", "שערו", "וקברו", "עמו", "נעשה", "לו", "גלגלין"]) ∧
    (interferes true true = true ∧ ¬ attachedRule false .hair) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Part) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 9 = ["חוץ", "מן", "השינים", "והשער", "והצפורן", "ובשעת", "חיבורן", "כולן", "טמאין"]) ∧
    (attachedRule true p ∧ ¬ attachedRule false p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BuriedClippingsAndAttachedHair
