import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.GesturesInDivorce
/-! 59a:10. Apply the same test to initiating and answering. Ben Beteira also accepts movements of the lips. Use the next discussion’s two reports with the divorce flag off. The separate provision for children covers both purchase and sale of movables. -/
namespace Talmud.BenBeteiraAndMovableProperty
open Catalog

def words : List String := ["מתני׳", "חרש", "רומז", "ונרמז", "ובן", "בתירא", "אומר", "קופץ", "ונקפץ", "במטלטלין", "הפעוטות", "מקחן", "מקח", "וממכרן", "ממכר", "במטלטלין:"]

abbrev signal1658 (lenient gesture lips : Bool) := gesture || (lenient && lips)
abbrev issue1658 := Talmud.GesturesInDivorce.disputed

def inPassage (p : Person) : Bool :=
  if p = «ben-beteira-movable-property» then decide ((words.drop 4).take 2 = ["ובן", "בתירא"]) else
  false

theorem textualCase (g l : Bool) :
    (inPassage «ben-beteira-movable-property» = true ∧
     (words.drop 1).take 9 = ["חרש", "רומז", "ונרמז", "ובן", "בתירא", "אומר", "קופץ", "ונקפץ", "במטלטלין"]) ∧
    (signal1658 false g l ≠ signal1658 true g l ↔ g = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

theorem consequence (v : Bool) :
    (inPassage «ben-beteira-movable-property» = true ∧
     (words.drop 9).take 7 = ["במטלטלין", "הפעוטות", "מקחן", "מקח", "וממכרן", "ממכר", "במטלטלין:"]) ∧
    (issue1658 v false = true ∧ (issue1658 v true = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BenBeteiraAndMovableProperty
