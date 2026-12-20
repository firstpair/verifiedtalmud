import VerifiedTalmud.Catalog
/-! 87b:11, 87b:12. In Rav Shimi bar Ashi’s example choose a time to remove the bird before dawn and a later time to return it after dawn. The bird is off the altar at the decisive boundary. After the objection of Rava bar Rav Ḥanan, compare contact with remaining suspended above the altar. Under a contact-only reading, lifting to sprinkle breaks retention. -/
namespace Talmud.DawnAndTheAirAboveTheAltar
open Catalog

def paragraph11 : List String := ["לרבה", "נמי", "משכחת", "לה", "כגון", "דאמר", "הריני", "מולקה", "על", "מנת", "להורידה", "קודם", "עמוד", "השחר", "ולהעלותה", "לאחר", "עמוד", "השחר"]
def paragraph12 : List String := ["להך", "גיסא", "מיהא", "תיפשוט", "דאויר", "מזבח", "כמזבח", "דמי", "דאי", "ס\"ד", "אויר", "מזבח", "לאו", "כמזבח", "דמי"]
def context87bp9 : List String := ["מתקיף", "לה", "רב", "שימי", "בר", "אשי", "אלמה", "לא", "משכחת", "לה", "כגון", "דאמר", "הריני", "מולקה", "על", "מנת", "להורידה", "למחר", "ולהעלותה", "ולהקטירה"]
def context87bp7 : List String := ["מתקיף", "לה", "רבא", "בר", "רב", "חנן", "ואי", "אמרת", "אויר", "מזבח", "כמזבח", "דמי", "עולת", "העוף", "דפסלה", "במחשבה", "היכי", "משכחת", "לה"]
def context87bp10 : List String := ["הניחא", "לרבא", "דאמר", "לינה", "מועלת", "בראש", "המזבח", "אלא", "לרבה", "דאמר", "אין", "לינה", "מועלת", "בראש", "המזבח", "ליתא", "למחשבתו"]
def context88ap1 : List String := ["חטאת", "העוף", "פסולה", "היכי", "מזה", "מדמה", "הוה", "ליה", "ירוד", "שאר", "פסולים", "היכי", "זריק", "להו", "מדמה"]
def words : List String := paragraph11 ++ paragraph12

def held (onTop over airCounts : Bool) := onTop || (over && airCounts)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["לרבה"]) else
  if p = «rav-shimi-b-ashi» then decide ((context87bp9.drop 2).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  if p = «rabbah-b-rav-chanan» then decide ((context87bp7.drop 2).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  false

theorem offAtDawn (down dawn up : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (context87bp10.drop 10).take 5 = ["אין", "לינה", "מועלת", "בראש", "המזבח"] ∧
     (words.drop 10).take 8 = ["להורידה", "קודם", "עמוד", "השחר", "ולהעלותה", "לאחר", "עמוד", "השחר"]) ∧
    (down < dawn → dawn < up → down ≤ dawn ∧ dawn < up ∧ down + 2 ≤ up) := by
  refine ⟨by decide, ?_⟩
  omega

theorem liftingToSprinkle (t a : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rabbah-b-rav-chanan» = true ∧
     (context88ap1.drop 0).take 6 = ["חטאת", "העוף", "פסולה", "היכי", "מזה", "מדמה"] ∧
     (words.drop 21).take 5 = ["תיפשוט", "דאויר", "מזבח", "כמזבח", "דמי"]) ∧
    (held t a true ≠ held t a false ↔ t = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.DawnAndTheAirAboveTheAltar
