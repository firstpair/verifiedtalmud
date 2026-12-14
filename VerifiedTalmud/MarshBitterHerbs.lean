import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13a:6–7. The second flag is the claim of the objection, that a name with a modifier disqualifies. Count each named kind once. -/
namespace Talmud.MarshBitterHerbs
open Catalog

def paragraph6 : List String := ["ואמר", "רב", "חסדא", "אמר", "רבינא", "בר", "שילא", "הני", "מרריתא", "דאגמא", "אדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח"]
def paragraph7 : List String := ["מיתיביה", "אזוב", "ולא", "אזוב", "יון", "ולא", "אזוב", "כוחלי", "ולא", "אזוב", "מדברי", "ולא", "אזוב", "רומי", "ולא", "אזוב", "שיש", "לו", "שם", "לווי"]

def words : List String := paragraph6 ++ paragraph7
abbrev fulfills (marshKind modifierDisqualifies : Bool) := !(marshKind && modifierDisqualifies)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «ravina-b-sheila» then decide ((words.drop 4).take 3 = ["רבינא", "בר", "שילא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ravina-b-sheila» = true ∧
     (words.drop 7).take 9 = ["הני", "מרריתא", "דאגמא", "אדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח"]) ∧
    (fulfills true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (g k d r : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ravina-b-sheila» = true ∧
     (words.drop 18).take 12 = ["ולא", "אזוב", "יון", "ולא", "אזוב", "כוחלי", "ולא", "אזוב", "מדברי", "ולא", "אזוב", "רומי"]) ∧
    (g = 1 → k = 1 → d = 1 → r = 1 → g + k + d + r = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MarshBitterHerbs
