import VerifiedTalmud.Catalog
/-! 14a:14–15. The flags mark that the handful was removed and that the intent was to eat the remainder or burn the handful tomorrow. Rabbi Yosei concedes that this is piggul and incurs karet. Ravina is taken as Ravina I (ravina-(i)), the colleague of Rav Ashi; Rabbi Yosei is the Tanna Rabbi Yosei ben Ḥalafta. The flags mark that the item is the handful and that it is the remainder. The handful itself cannot become piggul, so the intent must render the remainder piggul. -/
namespace Talmud.RavinaOnPiggulOfTheRemainder
open Catalog

def paragraph14 : List String := ["ועוד", "האמר", "רבינא", "תא", "שמע", "הקומץ", "את", "המנחה", "לאכול", "שיריה", "או", "להקטיר", "קומצה", "למחר", "מודה", "רבי", "יוסי", "בזו", "שפיגל", "וחייבין", "עליו", "כרת"]
def paragraph15 : List String := ["להקטיר", "קומצה", "לאיפגולי", "מאי", "אילימא", "לאיפגולי", "קומץ", "קומץ", "מי", "מיפגל", "והתנן", "אלו", "דברים", "שאין", "חייבין", "עליהן", "משום", "פיגול", "הקומץ", "כו'", "אלא", "פשיטא", "לאיפגולי", "שיריים", "השתא", "ומה", "התם", "דלא", "חשיב", "בהו", "בשיריים", "גופיה"]

def words : List String := paragraph14 ++ paragraph15
abbrev karetLiable (handfulRemoved intentTomorrow : Bool) : Bool := handfulRemoved && intentTomorrow
abbrev canBePiggul (isHandful isRemainder : Bool) : Bool := !isHandful && isRemainder

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (h i : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 8 = ["מודה", "רבי", "יוסי", "בזו", "שפיגל", "וחייבין", "עליו", "כרת"]) ∧
    (karetLiable h i = true ↔ h = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem consequence (h r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 3 = ["קומץ", "מי", "מיפגל"]) ∧
    (canBePiggul h r = true ↔ h = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.RavinaOnPiggulOfTheRemainder
