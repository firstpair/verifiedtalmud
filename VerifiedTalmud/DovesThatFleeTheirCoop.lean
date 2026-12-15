import VerifiedTalmud.Catalog
/-! 24a:17. The first flag marks a bird that tends to flee, the second one that returns to its coop at night. Trapping dovecote doves, which tend to flee, carries liability; geese and chickens do not. Plain Rav Mari is entered as rav-mari-b-rachel. The flags are as before. The distinction is fleeing from their coop; returning at night does not change it. -/
namespace Talmud.DovesThatFleeTheirCoop
open Catalog

def words : List String := ["רב", "מרי", "אמר", "הני", "עבידי", "לרבויי", "והני", "לא", "עבידי", "לרבויי", "כולהו", "נמי", "עבידי", "לרבויי", "לכלובן", "קאמרינן", "דעבידי", "לרבויי:"]

abbrev liableForTrapping (fleesFromCoop _entersAtNight : Bool) : Bool := fleesFromCoop

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 0).take 3 = ["רב", "מרי", "אמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 3).take 7 = ["הני", "עבידי", "לרבויי", "והני", "לא", "עבידי", "לרבויי"]) ∧
    (liableForTrapping true e = true ∧ liableForTrapping false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 14).take 3 = ["לכלובן", "קאמרינן", "דעבידי"]) ∧
    (liableForTrapping f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DovesThatFleeTheirCoop
