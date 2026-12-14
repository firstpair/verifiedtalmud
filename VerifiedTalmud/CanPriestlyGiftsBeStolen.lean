import VerifiedTalmud.Catalog
/-! 134a:4–7. Rav: against the butcher, since priestly gifts can be stolen; Rav Asi: against the buyer even then. Rav Asi, Rav’s colleague, is taken as Rav Assi I. The second flag marks Rav’s view. The owner may collect from either; the second flag marks that the owner has not despaired. -/
namespace Talmud.CanPriestlyGiftsBeStolen
open Catalog

def paragraph4 : List String := ["אמר", "לו", "מכור", "לי", "בני", "מעיה", "וכו':", "אמר", "רב", "לא", "שנו", "אלא", "ששקל", "לעצמו", "אבל", "שקל", "לו", "טבח", "הדין", "עם", "הטבח", "ורב", "אסי", "אמר", "אפי'", "שקל", "לו", "טבח", "הדין", "עמו"]
def paragraph5 : List String := ["לימא", "בדרב", "חסדא", "קא", "מיפלגי", "דאמר", "רב", "חסדא", "גזל", "ולא", "נתייאשו", "הבעלים", "ובא", "אחר", "ואכלו", "רצה", "מזה", "גובה", "רצה", "מזה", "גובה", "דמר", "אית", "ליה", "דרב", "חסדא", "ומר", "לית", "ליה", "דרב", "חסדא"]
def paragraph6 : List String := ["לא", "דכולי", "עלמא", "אית", "להו", "דרב", "חסדא", "והכא", "במתנות", "כהונה", "נגזלות", "קא", "מיפלגי", "דמר", "סבר", "נגזלות", "ומר", "סבר", "אין", "נגזלות"]
def paragraph7 : List String := ["איכא", "דמתני", "לה", "להא", "שמעתא", "בפני", "עצמה", "רב", "אמר", "מתנות", "כהונה", "נגזלות", "ורב", "אסי", "אמר", "מתנות", "כהונה", "אין", "נגזלות:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev claimAgainstButcher (weighedHimself giftsStealable : Bool) := !weighedHimself && giftsStealable
abbrev collectFromEither (stolen notDespaired : Bool) := stolen && notDespaired

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 3 = ["רב", "לא", "שנו"]) else
  if p = «rav-assi» then decide ((words.drop 21).take 3 = ["ורב", "אסי", "אמר"]) else
  if p = «rav-chisda» then decide ((words.drop 35).take 3 = ["דאמר", "רב", "חסדא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 7 = ["אבל", "שקל", "לו", "טבח", "הדין", "עם", "הטבח"]) ∧
    (claimAgainstButcher false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 38).take 7 = ["גזל", "ולא", "נתייאשו", "הבעלים", "ובא", "אחר", "ואכלו"]) ∧
    (collectFromEither true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CanPriestlyGiftsBeStolen
