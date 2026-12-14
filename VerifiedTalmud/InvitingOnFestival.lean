import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:10–11. A true flag marks a festival and a false flag the Sabbath. On a festival the concern is extra cooking for the guest, which Mareimar and Mar Zutra said they would not do. -/
namespace Talmud.InvitingOnFestival
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "ולהוי", "כגרף", "של", "רעי", "אמר", "ליה", "וכי", "עושין", "גרף", "של", "רעי", "לכתחלה:"]
def paragraph11 : List String := ["אדבריה", "רבא", "למר", "שמואל", "ודרש", "מזמנין", "את", "הנכרי", "בשבת", "ואין", "מזמנין", "את", "הנכרי", "בי\"ט", "גזרה", "שמא", "ירבה", "בשבילו:", "מרימר", "ומר", "זוטרא", "כי", "הוה", "מקלע", "להו", "נכרי", "בי\"ט", "אמרו", "ליה", "אי", "ניחא", "לך", "במאי", "דטריחא", "לן", "מוטב", "ואי", "לא", "טרחא", "יתירא", "אדעתא", "דידך", "לא", "טרחינן:"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayInvite (festival : Bool) := !festival

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  if p = «mareimar» then decide ((words.drop 36).take 1 = ["מרימר"]) else
  if p = «mar-zutra» then decide ((words.drop 38).take 1 = ["זוטרא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 23).take 9 = ["מזמנין", "את", "הנכרי", "בשבת", "ואין", "מזמנין", "את", "הנכרי", "בי\"ט"]) ∧
    (mayInvite f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 56).take 6 = ["טרחא", "יתירא", "אדעתא", "דידך", "לא", "טרחינן:"]) ∧
    (mayInvite true ≠ mayInvite false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.InvitingOnFestival
