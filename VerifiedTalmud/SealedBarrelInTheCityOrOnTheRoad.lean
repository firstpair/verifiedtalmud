import VerifiedTalmud.Catalog
/-! 31b:1–2. The first flag marks recognizing one’s own seal and closure, the second a barrel carried on the road. The baraita concerns a barrel in the city. In the city the recognized seal suffices; on the road it does not. -/
namespace Talmud.SealedBarrelInTheCityOrOnTheRoad
open Catalog

def paragraph1 : List String := ["השולח", "חבית", "של", "יין", "ביד", "כותי", "ושל", "ציר", "ושל", "מורייס", "ביד", "עובד", "כוכבים", "אם", "מכיר", "חותמו", "וסתמו", "מותר", "אם", "לאו", "אסור"]
def paragraph2 : List String := ["אמר", "רבי", "זירא", "לא", "קשיא", "כאן", "בעיר", "כאן", "בדרך"]

def words : List String := paragraph1 ++ paragraph2
abbrev sealedPermitted (recognized onRoad : Bool) : Bool := recognized && !onRoad

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 22).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 13).take 8 = ["אם", "מכיר", "חותמו", "וסתמו", "מותר", "אם", "לאו", "אסור"]) ∧
    (sealedPermitted s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 24).take 6 = ["לא", "קשיא", "כאן", "בעיר", "כאן", "בדרך"]) ∧
    (sealedPermitted true false = true ∧ sealedPermitted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SealedBarrelInTheCityOrOnTheRoad
