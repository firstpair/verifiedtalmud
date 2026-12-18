import VerifiedTalmud.Catalog
/-! 25a:7. The flag says whether the seeds were fit before rooting. They were fit before rooting. -/
namespace Talmud.DiverseKindsHadATimeOfFitness
open Catalog

def words : List String := ["וליפרוך", "מה", "לכלאי", "הכרם", "שכן", "לא", "היתה", "לו", "שעת", "הכושר", "א\"ר", "אדא", "בר", "אהבה", "זאת", "אומרת", "כלאי", "הכרם", "עיקרן", "נאסרין", "הואיל", "והיתה", "להן", "שעת", "הכושר", "קודם", "השרשה"]

abbrev fit2926 (beforeRooting : Bool) : Bool := beforeRooting

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 10).take 4 = ["א\"ר", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 0).take 10 = ["וליפרוך", "מה", "לכלאי", "הכרם", "שכן", "לא", "היתה", "לו", "שעת", "הכושר"]) ∧
    (fit2926 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 20).take 7 = ["הואיל", "והיתה", "להן", "שעת", "הכושר", "קודם", "השרשה"]) ∧
    (fit2926 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiverseKindsHadATimeOfFitness
