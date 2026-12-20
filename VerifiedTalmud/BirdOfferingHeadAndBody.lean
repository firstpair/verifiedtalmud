import VerifiedTalmud.Catalog
import VerifiedTalmud.WhenAnOfferingBecomesPiggul
/-! 64b:13, 64b:14, 64b:15, 64b:16, 64b:17. Read the prescribed burnt-offering sequence against the subsequent invalidating contrast. Holding the other requirements fixed, separation and nonseparation fit different offerings. For the burnt offering contrast requiring the head to be separated with the later preference to leave the body attached. Only the former is indispensable here. Count the body’s blood as necessary and sufficient for this test. A change affecting only the later salting and removal steps has no part in it. For a deviation in designation compare the bird sin and burnt offerings. The latter alone can be fit while failing to discharge the obligation. Reuse the earlier model of piggul for both bird types. Treat wrong place as the competing thought, assuming customary consumption and all other requirements. -/
namespace Talmud.BirdOfferingHeadAndBody
open Catalog

def paragraph13 : List String := ["מתני׳", "עולת", "העוף", "כיצד", "נעשית", "עלה", "לכבש", "ופנה", "לסובב", "בא", "לו", "לקרן", "דרומית", "מזרחית", "היה", "מולק", "את", "ראשה", "ממול", "ערפה", "ומבדיל", "ומיצה", "את", "דמה", "על", "קיר", "המזבח", "נטל", "את", "הראש", "והקיף", "בית", "מליקתו", "למזבח", "וספגו", "במלח", "וזרקו", "על", "גבי", "האשים"]
def paragraph14 : List String := ["בא", "לו", "לגוף", "והסיר", "את", "המוראה", "ואת", "הנוצה", "ואת", "בני", "המעיים", "היוצאין", "עמם", "והשליכן", "לבית", "הדשן", "שיסע", "ולא", "הבדיל", "ואם", "הבדיל", "כשר", "סופגו", "במלח", "וזרקו", "על", "גבי", "האשים"]
def paragraph15 : List String := ["לא", "הסיר", "המוראה", "ולא", "הנוצה", "ואת", "בני", "מעיים", "היוצאין", "עמם", "ולא", "ספגו", "במלח", "כל", "ששינה", "בה", "מאחר", "שמיצה", "את", "דמה", "כשירה", "הבדיל", "בחטאת", "ולא", "הבדיל", "בעולה", "פסול", "מיצה", "את", "דם", "הראש", "ולא", "מיצה", "דם", "הגוף", "פסולה", "דם", "הגוף", "ולא", "מיצה", "דם", "הראש", "כשירה"]
def paragraph16 : List String := ["חטאת", "העוף", "שמלקה", "שלא", "לשמה", "מיצה", "דמה", "שלא", "לשמה", "לשמה", "ושלא", "לשמה", "או", "שלא", "לשמה", "ולשמה", "פסול", "עולת", "העוף", "כשירה", "ובלבד", "שלא", "עלתה", "לבעלים", "לשם", "חובה"]
def paragraph17 : List String := ["אחד", "חטאת", "העוף", "ואחד", "עולת", "העוף", "שמלקן", "ושמיצה", "את", "דמן", "לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת", "ובלבד", "שיקריב", "המתיר", "כמצותו"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

def separation (burnt divided : Bool) := decide (burnt = divided)
def afterBlood (body _head : Bool) := body
def fit (burnt changed : Bool) := burnt || !changed
def credit (burnt changed : Bool) := fit burnt changed && !changed

theorem separateTheHead (b : Bool) :
    ((words.drop 18).take 3 = ["ממול", "ערפה", "ומבדיל"] ∧
     (words.drop 21).take 6 = ["ומיצה", "את", "דמה", "על", "קיר", "המזבח"]) ∧
    (separation b true ≠ separation b false ∧ (separation b true = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem splitTheBody (head splitBody : Bool) :
    ((words.drop 56).take 6 = ["שיסע", "ולא", "הבדיל", "ואם", "הבדיל", "כשר"]) ∧
    (separation true head ≠ (separation true head && !splitBody) ↔ head = true ∧ splitBody = true) := by
  refine ⟨by decide, ?_⟩
  cases head <;> cases splitBody <;> decide

theorem whichBlood (body head : Bool) :
    ((words.drop 95).take 9 = ["מיצה", "את", "דם", "הראש", "ולא", "מיצה", "דם", "הגוף", "פסולה"] ∧
     (words.drop 104).take 7 = ["דם", "הגוף", "ולא", "מיצה", "דם", "הראש", "כשירה"]) ∧
    (afterBlood body head ≠ (head || body) ↔ head = true ∧ body = false) := by
  refine ⟨by decide, ?_⟩
  cases body <;> cases head <;> decide

theorem validWithoutCredit (b c : Bool) :
    ((words.drop 111).take 5 = ["חטאת", "העוף", "שמלקה", "שלא", "לשמה"] ∧
     (words.drop 128).take 9 = ["עולת", "העוף", "כשירה", "ובלבד", "שלא", "עלתה", "לבעלים", "לשם", "חובה"]) ∧
    ((fit b c = true ∧ credit b c = false) ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem differentFaults (late steps place : Bool) :
    ((words.drop 155).take 6 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"] ∧
     (words.drop 161).take 3 = ["חוץ", "לזמנו", "פיגול"] ∧
     (words.drop 167).take 4 = ["ובלבד", "שיקריב", "המתיר", "כמצותו"]) ∧
    (WhenAnOfferingBecomesPiggul.piggul late steps place = true ↔ late = true ∧ steps = true ∧ place = false) := by
  refine ⟨by decide, ?_⟩
  cases late <;> cases steps <;> cases place <;> decide

end Talmud.BirdOfferingHeadAndBody
