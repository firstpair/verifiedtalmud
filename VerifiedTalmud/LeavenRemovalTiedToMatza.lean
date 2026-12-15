import VerifiedTalmud.Catalog
/-! 5a:2–3. The first flag marks that removal and the eating prohibition share a verse, the second that eating leaven is tied to eating matza; the time of removal follows when both hold. The verse fixing matza in the evening completes the chain; the second flag marks that link. -/
namespace Talmud.LeavenRemovalTiedToMatza
open Catalog

def paragraph2 : List String := ["השבתת", "שאור", "לאכילת", "חמץ", "דכתיב", "(שמות", "יב,", "יט)", "שבעת", "ימים", "שאור", "לא", "ימצא", "בבתיכם", "כי", "כל", "אוכל", "מחמצת", "ונכרתה"]
def paragraph3 : List String := ["ואכילת", "חמץ", "לאכילת", "מצה", "דכתיב", "(שמות", "יב,", "כ)", "כל", "מחמצת", "לא", "תאכלו", "בכל", "מושבותיכם", "תאכלו", "מצות", "(וגו')", "וכתיב", "ביה", "במצה", "(שמות", "יב,", "יח)", "בערב", "תאכלו", "מצות"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustRemoveBy (sameVerse tiedToMatza : Bool) : Bool := sameVerse && tiedToMatza

theorem textualCase (t : Bool) :
    ((words.drop 8).take 6 = ["שבעת", "ימים", "שאור", "לא", "ימצא", "בבתיכם"]) ∧
    (mustRemoveBy true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    ((words.drop 42).take 3 = ["בערב", "תאכלו", "מצות"]) ∧
    (mustRemoveBy s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LeavenRemovalTiedToMatza
