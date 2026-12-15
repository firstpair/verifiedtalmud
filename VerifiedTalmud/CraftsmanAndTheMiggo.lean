import VerifiedTalmud.Catalog
/-! 45b:2–4. The first flag marks an item held by a craftsman, the second an item that came from another person. A craftsman is not believed. The first flag marks one who could have claimed he bought it from the owner, the second that he claims the owner ordered the sale. Since he could have made the stronger claim, he is believed. -/
namespace Talmud.CraftsmanAndTheMiggo
open Catalog

def paragraph2 : List String := ["מיתיבי", "אביי", "ראה", "עבדו", "ביד", "אומן", "וטליתו", "ביד", "כובס", "אומר", "לו", "מה", "טיבו", "אצלך", "אתה", "מכרתו", "לי", "אתה", "נתתו", "לי", "במתנה", "לא", "אמר", "כלום", "בפני", "אמרת", "לו", "למוכרו", "וליתנו", "לו", "במתנה", "דבריו", "קיימין"]
def paragraph3 : List String := ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph4 : List String := ["אמר", "רבה", "סיפא", "ביוצא", "מתחת", "ידי", "אחר", "וקאמר", "ליה", "אחר", "בפני", "אמרת", "לו", "למוכרו", "וליתנו", "במתנה", "מיגו", "דאי", "בעי", "א\"ל", "מינך", "זבנתיה", "כי", "א\"ל", "נמי", "בפני", "אמרת", "לו", "למוכרו", "דבריו", "קיימין", "ומהימן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev believed (holdsAsCraftsman fromAnother : Bool) : Bool := !holdsAsCraftsman || fromAnother
abbrev miggo (couldClaimBought claimsOrder : Bool) : Bool := couldClaimBought

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["מיתיבי", "אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 39).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 10 = ["אתה", "מכרתו", "לי", "אתה", "נתתו", "לי", "במתנה", "לא", "אמר", "כלום"]) ∧
    (believed true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 55).take 3 = ["מיגו", "דאי", "בעי"]) ∧
    (miggo true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CraftsmanAndTheMiggo
