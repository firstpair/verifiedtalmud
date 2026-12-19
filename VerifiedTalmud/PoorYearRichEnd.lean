import VerifiedTalmud.Catalog
/-! 16b:3. The flag says whether the year began poor. Its end has a future. -/
namespace Talmud.PoorYearRichEnd
open Catalog

def words : List String := ["וא\"ר", "יצחק", "כל", "שנה", "שרשה", "בתחלתה", "מתעשרת", "בסופה", "שנא'", "(דברים", "יא,", "יב)", "מראשית", "השנה", "מרשית", "כתיב", "ועד", "אחרית", "סופה", "שיש", "לה", "אחרית"]

abbrev rich3494 (poorStart : Bool) : Bool := poorStart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["וא\"ר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 6 = ["כל", "שנה", "שרשה", "בתחלתה", "מתעשרת", "בסופה"]) ∧
    (rich3494 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 16).take 6 = ["ועד", "אחרית", "סופה", "שיש", "לה", "אחרית"]) ∧
    (rich3494 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoorYearRichEnd
