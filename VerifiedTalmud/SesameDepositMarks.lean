import VerifiedTalmud.Catalog
/-! 115b:2–4. The depositor argues from quantity and container. Equal measures do not distinguish two lots. Rav Ḥisda compares the case to the two scholars. Rava answers that identifying marks, not a matching measure, made that case. -/
namespace Talmud.SesameDepositMarks
open Catalog

def paragraph2 : List String := ["ההוא", "גברא", "דאפקיד", "שומשמי", "גבי", "חבריה", "אמר", "ליה", "הב", "לי", "שומשמי", "אמר", "ליה", "שקילתינהו", "והא", "כן", "וכן", "הויין", "ובחביתא", "רמיין", "א\"ל", "דידך", "שקלתינהו", "והני", "אחריני", "נינהו"]
def paragraph3 : List String := ["סבר", "רב", "חסדא", "למימר", "היינו", "שני", "תלמידי", "חכמים", "ולא", "אמרינן", "הנך", "אזלו", "לעלמא", "והני", "אחריני", "נינהו"]
def paragraph4 : List String := ["אמר", "ליה", "רבא", "מי", "דמי", "התם", "קאמרי", "סימנים", "הכא", "שומשמי", "מאי", "סימנא", "אית", "להו", "ודקאמר", "כן", "וכן", "הויין", "אימר", "חושבנא", "איתרמי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev identified (marks _measure : Bool) := marks

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 28).take 1 = ["חסדא"]) else
  if p = «rava» then decide ((words.drop 44).take 1 = ["רבא"]) else
  false

theorem textualCase (a b n : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["והא", "כן", "וכן", "הויין", "ובחביתא", "רמיין"]) ∧
    (a = n → b = n → a = b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 4 = ["היינו", "שני", "תלמידי", "חכמים"] ∧
     (words.drop 47).take 9 = ["התם", "קאמרי", "סימנים", "הכא", "שומשמי", "מאי", "סימנא", "אית", "להו"]) ∧
    (identified m c = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.SesameDepositMarks
