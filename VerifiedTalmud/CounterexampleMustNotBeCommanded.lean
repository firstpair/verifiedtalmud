import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:18–20. The flags mark something forbidden to a lay person, permitted on the altar, and commanded in that form. Rav Aḥa of Difti’s objection to Ravina leads to the answer that the omer offering is commanded so, and a commanded case does not refute. Reish Lakish offers the incense compound, forbidden to a lay person and permitted on the altar. It too is answered because its mitzvah is in that form; uncommanded cases refute only when both other conditions hold. -/
namespace Talmud.CounterexampleMustNotBeCommanded
open Catalog

def paragraph18 : List String := ["א\"ל", "רב", "אחא", "מדיפתי", "לרבינא", "א\"ה", "טריפה", "נמי", "תקריב", "ותתיר", "לאו", "שבתוכה", "אלא", "פריך", "הכי", "מה", "למנחת", "העומר", "שכן", "מצותה", "בכך"]
def paragraph19 : List String := ["ריש", "לקיש", "אמר", "משום", "דאיכא", "למימר", "מפטם", "הקטרת", "יוכיח", "שאסור", "להדיוט", "ומותר", "לגבוה", "מפטם", "גברא", "הוא"]
def paragraph20 : List String := ["אלא", "פטום", "הקטרת", "יוכיח", "שאסור", "להדיוט", "ומותר", "לגבוה", "מה", "לפטום", "הקטרת", "שכן", "מצותו", "בכך"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev refutes (forbiddenToLay permittedOnAltar commanded : Bool) := forbiddenToLay && permittedOnAltar && !commanded

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 1).take 3 = ["רב", "אחא", "מדיפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 4).take 1 = ["לרבינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 3 = ["ריש", "לקיש", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 6 = ["מה", "למנחת", "העומר", "שכן", "מצותה", "בכך"]) ∧
    (refutes true true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f p : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 37).take 8 = ["אלא", "פטום", "הקטרת", "יוכיח", "שאסור", "להדיוט", "ומותר", "לגבוה"]) ∧
    (refutes f p false = (f && p)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.CounterexampleMustNotBeCommanded
