import VerifiedTalmud.CatalogAdditions
/-! 34a:4. The flags mark repeated “or”s and a priest in the passage. The oath of utterance has the “or”s and an oath but no priest, and is not limited to monetary claims. The second definition’s flags mark sharing every feature of the analogy and differing in the result. The oath of utterance shares the features and yet is not limited to money, so the analogy fails. -/
namespace Talmud.ManyOrsWithoutAPriest
open Catalog

def words : List String := ["מתקיף", "לה", "רבה", "בר", "עולא", "(ויקרא", "ה,", "ד)", "או", "או", "ביטוי", "יוכיחו", "שהן", "אואין", "ויש", "עמהן", "שבועה", "ואין", "עמהן", "כהן", "ומדברים", "שלא", "בתביעת", "ממון"]

abbrev limitedToMoney (hasOrs withPriest : Bool) : Bool := hasOrs && withPriest
abbrev refutes (sharesFeature differsInResult : Bool) : Bool := sharesFeature && differsInResult

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((words.drop 2).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 8).take 12 = ["או", "או", "ביטוי", "יוכיחו", "שהן", "אואין", "ויש", "עמהן", "שבועה", "ואין", "עמהן", "כהן"]) ∧
    (limitedToMoney true false = false ∧ limitedToMoney o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 20).take 4 = ["ומדברים", "שלא", "בתביעת", "ממון"]) ∧
    (refutes true true = true ∧ refutes false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ManyOrsWithoutAPriest
