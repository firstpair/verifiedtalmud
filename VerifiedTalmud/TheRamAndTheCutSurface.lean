import VerifiedTalmud.Catalog
/-! 99a:1–4. Rava’s exceptional flavor rule is challenged from the sin offering. Compare the numerical inferences with simple majority for two components. Holding one positive forbidden quantity fixed, a hundredfold threshold implies sixtyfold, which implies strict majority. Test the exceptional permission itself, keeping ordinary rules elsewhere unchanged. Ravina limits this contrast with the ordinary case to the cut surface of the particular ram. -/
namespace Talmud.TheRamAndTheCutSurface
open Catalog

def paragraph1 : List String := ["וליגמר", "מיניה", "גלי", "רחמנא", "גבי", "חטאת", "(ויקרא", "ו,", "כ)", "כל", "אשר", "יגע", "בבשרה", "יקדש", "להיות", "כמוה", "שאם", "פסולה", "תפסל", "ואם", "כשרה", "תאכל", "כחמור", "שבה"]
def paragraph2 : List String := ["ומאי", "חזית", "דגמרינן", "מהאיך", "ליגמר", "מהאי", "חדוש", "הוא", "ומחדוש", "לא", "גמרינן"]
def paragraph3 : List String := ["אי", "הכי", "למאה", "וששים", "נמי", "לא", "ליגמר", "אטו", "אנן", "לקולא", "קא", "גמרינן", "לחומרא", "קא", "גמרינן", "דמדאורייתא", "ברובא", "בטיל"]
def paragraph4 : List String := ["רבינא", "אמר", "לא", "נצרכא", "אלא", "למקום", "חתך", "דאמר", "מקום", "חתך", "בעלמא", "אסור", "והכא", "שרי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def context98bp12 : List String := ["רבא", "אמר", "לא", "נצרכא", "אלא", "לטעם", "כעיקר", "דבקדשים", "אסור", "קא", "משמע", "לן", "דהכא", "שרי"]
def context99ap4 : List String := ["רבינא", "אמר", "לא", "נצרכא", "אלא", "למקום", "חתך", "דאמר", "מקום", "חתך", "בעלמא", "אסור", "והכא", "שרי"]
def stricter (ratio allowed forbidden : Nat) :=
  ratio * forbidden ≤ allowed
def cut (special atCut : Bool) := special && atCut
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context98bp12.drop 0).take 1 = ["רבא"]) else
  if p = «ravina-(i)» then decide ((context99ap4.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase (a f : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["כל", "אשר", "יגע", "בבשרה", "יקדש"] ∧
     (words.drop 30).take 5 = ["חדוש", "הוא", "ומחדוש", "לא", "גמרינן"] ∧
     (words.drop 37).take 2 = ["למאה", "וששים"] ∧
     (words.drop 47).take 3 = ["לחומרא", "קא", "גמרינן"]) ∧
    (0 < f → (stricter 100 a f → stricter 60 a f) ∧ (stricter 60 a f → f < a)) := by
  refine ⟨by decide, ?_⟩
  unfold stricter
  omega

theorem consequence (s c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 55).take 5 = ["לא", "נצרכא", "אלא", "למקום", "חתך"] ∧
     (words.drop 61).take 6 = ["מקום", "חתך", "בעלמא", "אסור", "והכא", "שרי"]) ∧
    (cut s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.TheRamAndTheCutSurface
