import VerifiedTalmud.Catalog
/-! 75b:5. The first flag marks a firstborn the priest dedicated to Temple maintenance, the second that the Temple’s profit outweighs the disgrace to the firstborn. Without the dedication one may not weigh its meat by the litra. The flags are as before. The dilemma is whether the Temple’s profit or the disgrace of the firstborn prevails; weighing is allowed exactly if the profit prevails. The question is left open. -/
namespace Talmud.WeighingAConsecratedFirstborn
open Catalog

def words : List String := ["בעי", "רמי", "בר", "חמא", "התפיס", "בכור", "לבדק", "הבית", "מהו", "שישקול", "בליטרא", "רווחא", "דהקדש", "עדיף", "או", "דלמא", "זילותא", "דבכור", "עדיף"]

abbrev mayWeigh (dedicated profitFirst : Bool) : Bool := dedicated && profitFirst

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 4 = ["התפיס", "בכור", "לבדק", "הבית"]) ∧
    (mayWeigh false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 11).take 8 = ["רווחא", "דהקדש", "עדיף", "או", "דלמא", "זילותא", "דבכור", "עדיף"]) ∧
    (mayWeigh true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WeighingAConsecratedFirstborn
