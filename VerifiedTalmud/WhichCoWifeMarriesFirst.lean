import VerifiedTalmud.Catalog
/-! 119b:16. Compare crediting the co-wife’s evidence on its own with crediting it because she herself would face the consequences. Use her own remarriage as the test of reliance. In the continuation, once the reporting woman has acted, either explanation permits the other to marry. Only acting before her can distinguish the grounds. -/
namespace Talmud.WhichCoWifeMarriesFirst
open Catalog

def words : List String := ["למאי", "נפקא", "מינה"]
def context119bp15 : List String := ["בעי", "רבא", "מאי", "טעמא", "דרבי", "אלעזר", "משום", "דקסבר", "צרה", "מעידה", "לחברתה", "או", "דלמא", "משום", "דהיא", "לא", "מקלקלא", "נפשה"]
def context120ap1 : List String := ["לאנסובי", "לצרה", "מקמי", "דידה", "אי", "אמרת", "צרה", "מעידה", "לחברתה", "אף", "על", "גב", "דלא", "אינסיב", "מנסבינן", "לה", "לצרה", "אי", "אמרת", "משום", "דהיא", "לא", "מקלקלא", "נפשה", "אינסיב", "מנסבינן", "לה", "לצרה", "אי", "לא", "אינסיב", "לא", "מנסבינן", "לה"]


def allowed (independent witnessRemarried : Bool) :=
  independent || witnessRemarried

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context119bp15.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context119bp15.drop 4).take 2 = ["דרבי", "אלעזר"]) else
  false

theorem pointOfDifference (first : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context119bp15.drop 8).take 3 = ["צרה", "מעידה", "לחברתה"] ∧
     (words.drop 0).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    (allowed true first ≠ allowed false first ↔ first = false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem afterReliance (independent : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (context120ap1.drop 0).take 4 = ["לאנסובי", "לצרה", "מקמי", "דידה"] ∧
     (context120ap1.drop 28).take 6 = ["אי", "לא", "אינסיב", "לא", "מנסבינן", "לה"] ∧
     (words.drop 0).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    (allowed independent true = true ∧ (allowed independent false = true ↔ independent = true)) := by
  refine ⟨by decide, ?_⟩
  cases independent <;> decide

end Talmud.WhichCoWifeMarriesFirst
