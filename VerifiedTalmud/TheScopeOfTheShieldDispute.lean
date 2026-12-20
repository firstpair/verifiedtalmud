import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:14, 15b:15. The concern includes possible violence in escape even absent a prior killing. Test exactly when adding that risk extends a rule limited to known conduct. The proposed generalization would reach other support as well. Rav’s response invokes practical impossibility in the grain example. Parameterize that limit, leaving the two shield opinions distinct. -/
namespace Talmud.TheScopeOfTheShieldDispute
open Catalog

def paragraph14 : List String := ["ואי", "דלא", "קטיל", "אמאי", "לא", "לעולם", "דלא", "קטיל", "והב\"ע", "במשמוטא", "דזימנין", "דעביד", "לאצולי", "נפשיה"]
def paragraph15 : List String := ["תנו", "רבנן", "אין", "מוכרין", "להן", "תריסין", "וי\"א", "מוכרין", "להן", "תריסין", "מ\"ט", "אילימא", "משום", "דמגנו", "עלייהו", "אי", "הכי", "אפילו", "חיטי", "ושערי", "נמי", "לא", "אמר", "רב"]
def context15bp13 : List String := ["א\"ר", "דימי", "בר", "אבא", "כדרך", "שאסור", "למכור", "לעובד", "כוכבים", "אסור", "למכור", "ללסטים", "ישראל", "ה\"ד", "אי", "דחשיד", "דקטיל", "פשיטא", "היינו", "עובד", "כוכבים"]
def context16ap1 : List String := ["אי", "אפשר", "ה\"נ"]
def words : List String := paragraph14 ++ paragraph15

def objection (known risk : Bool) := known || risk
def broad (support essential : Bool) := support && !essential

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-abba» then decide ((context15bp13.drop 1).take 3 = ["דימי", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 36).take 2 = ["אמר", "רב"]) else
  false

theorem bandit (known risk : Bool) :
    (inPassage «rav-dimi-b-abba» = true ∧
     (words.drop 5).take 3 = ["לעולם", "דלא", "קטיל"] ∧
     (words.drop 10).take 4 = ["דזימנין", "דעביד", "לאצולי", "נפשיה"]) ∧
    (objection known risk ≠ known ↔ known = false ∧ risk = true) := by
  refine ⟨by decide, ?_⟩
  cases known <;> cases risk <;> decide

theorem defense (impossible : Bool) :
    (inPassage «rav» = true ∧
     (context16ap1.drop 0).take 3 = ["אי", "אפשר", "ה\"נ"] ∧
     (words.drop 16).take 4 = ["אין", "מוכרין", "להן", "תריסין"] ∧
     (words.drop 31).take 7 = ["אפילו", "חיטי", "ושערי", "נמי", "לא", "אמר", "רב"]) ∧
    (broad true impossible = !impossible) := by
  refine ⟨by decide, ?_⟩
  cases impossible <;> decide

end Talmud.TheScopeOfTheShieldDispute
