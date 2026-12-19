import VerifiedTalmud.Catalog
/-! 46a:17. Classify the historical burial assignments of the Mishnah. Family burial is excluded at this initial stage in all four cases. After decomposition and gathering of the bones, compare the type of destination, without assuming that different families have one grave. -/
namespace Talmud.TwoCourtPlotsAndLaterReburial
open Catalog

def words : List String := ["ולא", "היו", "קוברין", "אותו", "בקברות", "אבותיו", "אלא", "שתי", "בתי", "קברות", "היו", "מתוקנין", "לבית", "דין", "אחת", "לנהרגין", "ולנחנקין", "ואחת", "לנסקלין", "ולנשרפין", "נתעכל", "הבשר", "מלקטין", "את", "העצמות", "וקוברין", "אותן", "במקומן", "והקרובים", "באים", "ושואלים", "בשלום", "הדיינין", "ובשלום", "העדים", "כלומר", "שאין", "בלבנו", "עליכם", "שדין", "אמת", "דנתם"]

inductive Category where
  | sword | strangling | stones | fire
  deriving DecidableEq
inductive Place where
  | first | second | family
  deriving DecidableEq
def plot (c : Category) (later : Bool) : Place :=
  if later then .family else
  match c with
  | .sword | .strangling => .first
  | .stones | .fire => .second

theorem textualCase (x : Category) :
    ((words.drop 0).take 6 = ["ולא", "היו", "קוברין", "אותו", "בקברות", "אבותיו"] ∧
     (words.drop 7).take 7 = ["שתי", "בתי", "קברות", "היו", "מתוקנין", "לבית", "דין"] ∧
     (words.drop 14).take 6 = ["אחת", "לנהרגין", "ולנחנקין", "ואחת", "לנסקלין", "ולנשרפין"]) ∧
    (plot x false ≠ .family ∧ (plot x false = .first ↔ x = .sword ∨ x = .strangling)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x y : Category) :
    ((words.drop 20).take 8 = ["נתעכל", "הבשר", "מלקטין", "את", "העצמות", "וקוברין", "אותן", "במקומן"]) ∧
    (plot x true = plot y true ∧ plot x false ≠ plot x true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TwoCourtPlotsAndLaterReburial
