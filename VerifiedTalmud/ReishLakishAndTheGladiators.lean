import VerifiedTalmud.Catalog
/-! 47a:4–5. The flags mark the captive’s last day and a request. By tradition captors grant any request on the last day so that the captive forgives his blood. Counted in half-blows: he promised one and a half blows (3 halves). Each captive died after a single blow (2 halves), so half a blow remained, as he told them. -/
namespace Talmud.ReishLakishAndTheGladiators
open Catalog

def paragraph4 : List String := ["ריש", "לקיש", "זבין", "נפשיה", "ללודאי", "שקל", "בהדיה", "חייתא", "וגלגלתא", "אמר", "גמירי", "דיומא", "בתרא", "כל", "דבעי", "מינייהו", "עבדי", "ליה", "כי", "היכי", "דליחול", "אדמיה"]
def paragraph5 : List String := ["יומא", "בתרא", "אמרו", "ליה", "מאי", "ניחא", "לך", "אמר", "להו", "בעינא", "אקמטינכו", "ואותבינכו", "וכל", "חד", "מינייכו", "אמחי'", "חייתא", "ופלגא", "קמטינהו", "ואותבינהו", "כל", "חד", "מינייהו", "כד", "מחייה", "חד", "חייתא", "נפק", "נשמתיה", "חרקיניה", "לשיניה", "א\"ל", "אחוכי", "קא", "מחייכת", "בי", "אכתי", "פש", "לך", "גבי", "פלגא", "דחייתא", "קטלינהו", "כולהו"]

def words : List String := paragraph4 ++ paragraph5
abbrev granted (lastDay requested : Bool) : Bool := lastDay && requested
abbrev halvesLeft (promised delivered : Nat) : Nat := promised - delivered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["ריש", "לקיש", "זבין", "נפשיה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 7 = ["דיומא", "בתרא", "כל", "דבעי", "מינייהו", "עבדי", "ליה"]) ∧
    (granted true true = true ∧ granted false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 37).take 3 = ["אמחי'", "חייתא", "ופלגא"]) ∧
    (halvesLeft 3 g = 1 ↔ g = 2) := by
  refine ⟨by decide, ?_⟩
  unfold halvesLeft
  omega

end Talmud.ReishLakishAndTheGladiators
