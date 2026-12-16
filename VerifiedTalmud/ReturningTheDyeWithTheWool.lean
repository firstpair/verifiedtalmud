import VerifiedTalmud.Catalog
/-! 101a:4–10. Assume both items belong to the same owner and the dyed item is returned. If dye is not separately returned, the value gained can still cover the original dye value. The basket gains no value. If the dye is not returned as part of the basket, its entire original value remains outstanding. If it is returned, nothing remains due. -/
namespace Talmud.ReturningTheDyeWithTheWool
open Catalog

def paragraph4 : List String := ["איבעיא", "להו", "יש", "שבח", "סמנין", "על", "הצמר", "או", "אין", "שבח", "סמנין", "על", "הצמר"]
def paragraph5 : List String := ["היכי", "דמי", "אילימא", "דגזל", "סמנין", "ודקינהו", "ותרנהו", "וצבע", "בהן", "תיפוק", "ליה", "משום", "דקנינהו", "בשינוי"]
def paragraph6 : List String := ["לא", "צריכא", "דגזל", "סמנין", "שרויין", "וצבע", "בהו", "מאי", "יש", "שבח", "סמנין", "על", "גבי", "צמר", "דאמר", "ליה", "הב", "לי", "סמנאי", "דשקלתינהו", "או", "דלמא", "אין", "שבח", "סמנין", "על", "גבי", "הצמר", "דא\"ל", "לית", "לך", "גבאי", "ולא", "מידי"]
def paragraph7 : List String := ["אמרי", "ואי", "אין", "שבח", "סמנין", "על", "גבי", "צמר", "מי", "מצי", "אמר", "ליה", "לית", "לך", "גבאי", "ולא", "מידי", "נימא", "ליה", "הב", "לי", "סמנאי", "דאפסדתינהו"]
def paragraph8 : List String := ["אלא", "להך", "גיסא", "אין", "שבח", "סמנין", "על", "גבי", "הצמר", "ובעי", "שלומי", "ליה", "או", "דלמא", "יש", "שבח", "סמנין", "על", "גבי", "צמר", "וא\"ל", "הא", "מנחי", "קמך", "שקלינהו", "שקלינהו", "במאי", "שקליה", "בצפון", "צפון", "עבורי", "מיעבר", "השבה", "לא", "עביד"]
def paragraph9 : List String := ["אלא", "הב\"ע", "כגון", "דגזל", "צמר", "וסמנין", "דחד", "וצבעיה", "לההוא", "צמר", "בהנך", "סמנין", "וקא", "מהדר", "ליה", "ניהליה", "לצמר", "יש", "שבח", "סמנין", "ע\"ג", "הצמר", "וקא", "מהדר", "ליה", "סמנין", "וצמר", "או", "דלמא", "אין", "שבח", "סמנין", "על", "גבי", "צמר", "וצמר", "מהדר", "ליה", "סמנין", "לא", "מהדר", "ליה"]
def paragraph10 : List String := ["אמרי", "תיפוק", "ליה", "דאייקר", "ליה", "ניהליה", "בדמי", "לא", "צריכא", "דזל", "ציבעא", "ואיבעית", "אימא", "כגון", "שצבע", "בהו", "קופא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev shortfall304 (dye gain : Nat) := dye - gain

theorem textualCase (d g : Nat) :
    ((words.drop 2).take 11 = ["יש", "שבח", "סמנין", "על", "הצמר", "או", "אין", "שבח", "סמנין", "על", "הצמר"] ∧
     (words.drop 122).take 4 = ["דגזל", "צמר", "וסמנין", "דחד"] ∧
     (words.drop 164).take 4 = ["דאייקר", "ליה", "ניהליה", "בדמי"]) ∧
    (shortfall304 d g = 0 ↔ d ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall304
  omega

theorem consequence (d : Nat) :
    ((words.drop 170).take 2 = ["דזל", "ציבעא"] ∧
     (words.drop 174).take 4 = ["כגון", "שצבע", "בהו", "קופא"]) ∧
    (0 < d → shortfall304 d 0 = d ∧ 0 < shortfall304 d 0) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall304
  omega

end Talmud.ReturningTheDyeWithTheWool
