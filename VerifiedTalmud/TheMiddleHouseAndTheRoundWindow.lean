import VerifiedTalmud.Catalog
/-! 76a:1, 76a:14–15, 76a:17. In Rav’s ruling transmitted by Rabba bar Avuha and Rav Naḥman, either outer house is a gatehouse. The middle holds the eruv. Both roles independently exclude the obligation in this arrangement. Sample the height lying within ten in any common discrete unit. The overlap test is monotone, so once a small positive overlap suffices the case with more below is automatic. Use the passage’s three-to-one convention for the circumference given a diameter. Twelve suffices at diameter four. This preliminary calculation ignores the corners of the required square, as the next response notes. -/
namespace Talmud.TheMiddleHouseAndTheRoundWindow
open Catalog

def paragraph1 : List String := ["זה", "נעשה", "בית", "שער", "לזה", "וזה", "נעשה", "בית", "שער", "לזה", "אמצעי", "הוה", "ליה", "בית", "שמניחין", "בו", "עירוב", "ואין", "צריך", "ליתן", "את", "הפת"]
def paragraph14 : List String := ["השתא", "כולו", "למעלה", "מי'", "ומקצתו", "בתוך", "י'", "אמרת", "מערבין", "שנים", "ואם", "רצו", "מערבין", "א'", "כולו", "בתוך", "י'", "ומקצתו", "למעלה", "מי'", "מיבעיא"]
def paragraph15 : List String := ["זו", "ואצ\"ל", "זו", "קתני"]
def paragraph17 : List String := ["מכדי", "כל", "שיש", "בהיקפו", "שלשה", "טפחים", "יש", "בו", "ברוחבו", "טפח", "בתריסר", "סגיא"]
def context75bp16 : List String := ["א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "ב'", "חצירות", "וג'", "בתים", "ביניהן", "זה", "בא", "דרך", "זה", "ונותן", "עירובו", "בזה", "וזה", "בא", "דרך", "זה", "ונותן", "עירובו", "בזה"]
def context76ap16 : List String := ["א\"ר", "יוחנן", "חלון", "עגול", "צריך", "שיהא", "בהיקפו", "עשרים", "וארבעה", "טפחים", "ושנים", "ומשהו", "מהן", "בתוך", "י'", "שאם", "ירבענו", "נמצא", "משהו", "בתוך", "י'"]
def context76bp1 : List String := ["הני", "מילי", "בעיגולא", "אבל", "בריבועא", "בעינן", "טפי"]
def words : List String := paragraph1 ++ paragraph14 ++ paragraph15 ++ paragraph17

def bread (gate deposit : Bool) := !gate && !deposit
def lowPart (n : Nat) := 0 < n
def circle (d : Nat) := 3*d

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context75bp16.drop 1).take 2 = ["נחמן", "אמר"]) else
  if p = «rabbah-b-avuha» then decide ((context75bp16.drop 3).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((context75bp16.drop 6).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context76ap16.drop 1).take 3 = ["יוחנן", "חלון", "עגול"]) else
  false

theorem threeHouses (g d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 10 = ["זה", "נעשה", "בית", "שער", "לזה", "וזה", "נעשה", "בית", "שער", "לזה"] ∧
     (words.drop 13).take 9 = ["בית", "שמניחין", "בו", "עירוב", "ואין", "צריך", "ליתן", "את", "הפת"]) ∧
    (bread true d = false ∧ bread g true = false ∧ (bread g d = true ↔ g = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem strongerCase (x y : Nat) :
    ((words.drop 23).take 6 = ["כולו", "למעלה", "מי'", "ומקצתו", "בתוך", "י'"] ∧
     (words.drop 43).take 4 = ["זו", "ואצ\"ל", "זו", "קתני"]) ∧
    (lowPart x → x ≤ y → lowPart y) := by
  refine ⟨by decide, ?_⟩
  unfold lowPart
  omega

theorem ratio (d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context76bp1.drop 3).take 4 = ["אבל", "בריבועא", "בעינן", "טפי"] ∧
     (words.drop 48).take 11 = ["כל", "שיש", "בהיקפו", "שלשה", "טפחים", "יש", "בו", "ברוחבו", "טפח", "בתריסר", "סגיא"]) ∧
    ((12 ≤ circle d ↔ 4 ≤ d) ∧ circle 4 < 24) := by
  refine ⟨by decide, ?_⟩
  unfold circle
  omega

end Talmud.TheMiddleHouseAndTheRoundWindow
