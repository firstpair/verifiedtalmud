import VerifiedTalmud.Catalog
/-! 94b:3–4. The first flag marks a sloping roof, the second a breach at the corner. When both hold, one cannot say the edge of the roof descends and seals. Shmuel speaks of a breach wider than ten cubits, which is no longer an entrance. -/
namespace Talmud.BreachedInTheCornerWithSlopingRoof
open Catalog

def paragraph3 : List String := ["אמרי", "דבי", "רב", "משמיה", "דרב", "כגון", "שנפרץ", "בקרן", "זוית", "וקירויו", "באלכסון", "דליכא", "למימר", "פי", "תקרה", "יורד", "וסותם"]
def paragraph4 : List String := ["ושמואל", "אמר", "אפילו", "ביתר", "מעשר", "אי", "הכי", "מרוח", "אחת", "נמי"]

def words : List String := paragraph3 ++ paragraph4
abbrev roofEdgeSeals (slopingRoof cornerBreach : Bool) : Bool := !(slopingRoof && cornerBreach)
abbrev breachIsEntrance (width : Nat) : Bool := width ≤ 10

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["משמיה", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 6 = ["כגון", "שנפרץ", "בקרן", "זוית", "וקירויו", "באלכסון"]) ∧
    (roofEdgeSeals true true = false ∧ roofEdgeSeals false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 5 = ["ושמואל", "אמר", "אפילו", "ביתר", "מעשר"]) ∧
    (breachIsEntrance 11 = false ∧ breachIsEntrance 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreachedInTheCornerWithSlopingRoof
