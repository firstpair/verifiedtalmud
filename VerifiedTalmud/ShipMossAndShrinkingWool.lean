import VerifiedTalmud.Catalog
/-! 20b:12–13. The first flag marks moss that crumbles, the second moss from ships. Ditch moss crumbles and makes no wick, so Rav Pappa says it is the moss on ships. The first flag marks our Tanna, the second a material that can serve as a wick. Wool shrinks and hair is scorched, so he had no need to list them. -/
namespace Talmud.ShipMossAndShrinkingWool
open Catalog

def paragraph12 : List String := ["ולא", "בירוקה", "שעל", "כו':", "מאי", "היא", "אילימא", "אוכמתא", "דחריצי", "איפרוכי", "מפרכן", "אלא", "אמר", "רב", "פפא", "אוכמתא", "דארבא"]
def paragraph13 : List String := ["תנא", "הוסיפו", "עליהן", "של", "צמר", "ושל", "שער", "ותנא", "דידן", "צמר", "מכווץ", "כוויץ", "שער", "איחרוכי", "מיחרך:"]

def words : List String := paragraph12 ++ paragraph13
abbrev mossMeant (crumbles onShips : Bool) : Bool := onShips && !crumbles
abbrev needsListing (ourTanna usable : Bool) : Bool := !ourTanna || usable

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 6 = ["אלא", "אמר", "רב", "פפא", "אוכמתא", "דארבא"]) ∧
    (mossMeant false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 26).take 3 = ["צמר", "מכווץ", "כוויץ"]) ∧
    (needsListing true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ShipMossAndShrinkingWool
