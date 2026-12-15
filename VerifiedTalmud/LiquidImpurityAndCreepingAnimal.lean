import VerifiedTalmud.Catalog
/-! 82a:4–5. The first flag marks impurity that is only rabbinic, such as impurity from liquids, the second impurity by Torah law. The first clause, where the piece is nullified, concerns rabbinic impurity; the latter clause concerns Torah law. Impurity from a creeping animal is by Torah law, so the Gemara infers that such a piece would not be nullified. -/
namespace Talmud.LiquidImpurityAndCreepingAnimal
open Catalog

def paragraph4 : List String := ["ולר\"ל", "מאי", "שנא", "רישא", "ומ\"ש", "סיפא", "א\"ר", "שישא", "בריה", "דרב", "אידי", "רישא", "בטומאת", "משקין", "דרבנן", "סיפא", "דאורייתא"]
def paragraph5 : List String := ["אבל", "טומאת", "שרץ", "מאי", "לא", "תעלה"]

def words : List String := paragraph4 ++ paragraph5
abbrev nullified (rabbinic torahImpurity : Bool) : Bool := rabbinic && !torahImpurity

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 7).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 11).take 4 = ["רישא", "בטומאת", "משקין", "דרבנן"]) ∧
    (nullified true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 17).take 6 = ["אבל", "טומאת", "שרץ", "מאי", "לא", "תעלה"]) ∧
    (nullified false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiquidImpurityAndCreepingAnimal
