import VerifiedTalmud.Catalog
/-! 26a:13–14. Represent the expected pattern as indicating the adverse outcome in the discussion. The initial objection assumes that pattern. The reply treats deterioration in other limbs as lacking the evidentiary force of the usual pattern. Model only the inference in this passage. -/
namespace Talmud.RavHunaAndAtypicalDeterioration
open Catalog

def paragraph13 : List String := ["ומותרת", "לבעלה", "פשיטא", "אמר", "רב", "הונא", "במתנוונה", "מתנוונה", "הא", "בדקוה", "מיא"]
def paragraph14 : List String := ["במתנוונה", "דרך", "אברים", "מהו", "דתימא", "הא", "זנויי", "זנאי", "והא", "דלא", "בדקוה", "מיא", "כי", "אורחיה", "משום", "דבאונס", "זנאי", "ולגבי", "כהן", "אסירא", "קא", "משמע", "לן"]

def words : List String := paragraph13 ++ paragraph14
abbrev indicates (deteriorates usualPattern : Bool) := deteriorates && usualPattern

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 4 = ["אמר", "רב", "הונא", "במתנוונה"] ∧
     (words.drop 7).take 4 = ["מתנוונה", "הא", "בדקוה", "מיא"]) ∧
    (indicates true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 3 = ["במתנוונה", "דרך", "אברים"] ∧
     (words.drop 28).take 6 = ["ולגבי", "כהן", "אסירא", "קא", "משמע", "לן"]) ∧
    (indicates d false = indicates false false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavHunaAndAtypicalDeterioration
