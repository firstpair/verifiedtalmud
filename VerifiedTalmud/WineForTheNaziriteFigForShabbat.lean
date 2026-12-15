import VerifiedTalmud.Catalog
/-! 6a:3–4. The first flag marks wine, the second a quarter-log. The vine gives a quarter-log of wine for the nazirite. The first flag marks food, the second the bulk of a dried fig. The fig gives the dried-fig bulk for carrying out on Shabbat. -/
namespace Talmud.WineForTheNaziriteFigForShabbat
open Catalog

def paragraph3 : List String := ["גפן", "כדי", "רביעית", "יין", "לנזיר"]
def paragraph4 : List String := ["תאנה", "כגרוגרת", "להוצאת", "שבת"]

def words : List String := paragraph3 ++ paragraph4
abbrev naziriteLiable (wine quarterLog : Bool) : Bool := wine && quarterLog
abbrev carryingLiable (food driedFigBulk : Bool) : Bool := food && driedFigBulk

theorem textualCase (q : Bool) :
    ((words.drop 0).take 5 = ["גפן", "כדי", "רביעית", "יין", "לנזיר"]) ∧
    (naziriteLiable true q = q) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (d : Bool) :
    ((words.drop 5).take 4 = ["תאנה", "כגרוגרת", "להוצאת", "שבת"]) ∧
    (carryingLiable true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WineForTheNaziriteFigForShabbat
