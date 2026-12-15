import VerifiedTalmud.Catalog
/-! 37a:6. The first flag marks the flavor of wine, the second its substance. If the water has the flavor of wine he is liable, as if he drank the wine itself. From here all Torah prohibitions are judged: the flavor counts like the substance, and only where neither is present is there no liability. -/
namespace Talmud.FlavorLikeSubstance
open Catalog

def words : List String := ["לכדתניא", "משרת", "ליתן", "טעם", "כעיקר", "שאם", "שרה", "ענבים", "במים", "ויש", "בהן", "טעם", "יין", "חייב", "ומכאן", "אתה", "דן", "כל", "איסורין", "שבתורה"]

abbrev liable (hasFlavor hasSubstance : Bool) : Bool := hasFlavor || hasSubstance

theorem textualCase (s : Bool) :
    ((words.drop 5).take 9 = ["שאם", "שרה", "ענבים", "במים", "ויש", "בהן", "טעם", "יין", "חייב"]) ∧
    (liable true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 14).take 6 = ["ומכאן", "אתה", "דן", "כל", "איסורין", "שבתורה"]) ∧
    (liable false false = false ∧ liable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlavorLikeSubstance
