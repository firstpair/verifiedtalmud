import VerifiedTalmud.Catalog
/-! 19b:9. Use the continuation’s alternative that the decree concerns soil for both. Compare a fixed ordinary term with restarting the original duration under that same premise. Switch to years for the narrative. The initial seven plus a seven-year restart already reach Rabbi Yehuda’s fourteen. The first account has a further seven after impurity. This arithmetic does not resolve the interpretation on the next side. -/
namespace Talmud.TheSoilAndTheSizeOfThePenalty
open Catalog

def words : List String := ["גמ׳", "קתני", "רישא", "בית", "שמאי", "אומרים", "נזיר", "שלשים", "יום", "ובה\"א", "נזיר", "בתחלה", "לימא", "בהא", "קמיפלגי", "דבית", "שמאי", "סברי", "ארץ", "העמים", "משום", "גושה", "גזרו", "עליה"]
def context19bp8 : List String := ["מעשה", "בהילני", "המלכה", "שהלך", "בנה", "למלחמה", "ואמרה", "אם", "יבוא", "בני", "מן", "המלחמה", "בשלום", "אהא", "נזירה", "שבע", "שנים", "ובא", "בנה", "מן", "המלחמה", "והיתה", "נזירה", "שבע", "שנים", "ובסוף", "שבע", "שנים", "עלתה", "לארץ", "והורוה", "ב\"ה", "שתהא", "נזירה", "עוד", "שבע", "שנים", "אחרות", "ובסוף", "שבע", "שנים", "נטמאת", "ונמצאת", "נזירה", "עשרים", "ואחת", "שנה", "אמר", "רבי", "יהודה", "לא", "היתה", "נזירה", "אלא", "ארבע", "עשרה", "שנה:"]
def context19bp7 : List String := ["מתני׳", "מי", "שנזר", "נזירות", "הרבה", "והשלים", "את", "נזירותו", "ואח\"כ", "בא", "לארץ", "בש\"א", "נזיר", "שלשים", "יום", "ובית", "הילל", "אומרים", "נזיר", "בתחלה"]
def context20ap1 : List String := ["ובית", "הלל", "סברי", "משום", "אוירא", "גזרו", "עליה", "לא", "דכולי", "עלמא", "משום", "גושה", "גזרו", "עליה", "וב\"ש", "סברי", "בסתם", "נזירות", "קניסנא", "וב\"ה", "סברי", "כי", "קניסנא", "בתחילת", "נזירות:"]


def additional (restart : Bool) (days : Nat) := if restart then days else 30

def inPassage (p : Person) : Bool :=
  if p = «queen-helena» then decide ((context19bp8.drop 1).take 2 = ["בהילני", "המלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context19bp8.drop 47).take 3 = ["אמר", "רבי", "יהודה"]) else
  false

theorem commonBasis (n : Nat) :
    ((context19bp7.drop 15).take 5 = ["ובית", "הילל", "אומרים", "נזיר", "בתחלה"] ∧
     (context20ap1.drop 7).take 7 = ["לא", "דכולי", "עלמא", "משום", "גושה", "גזרו", "עליה"] ∧
     (words.drop 3).take 6 = ["בית", "שמאי", "אומרים", "נזיר", "שלשים", "יום"] ∧
     (words.drop 20).take 4 = ["משום", "גושה", "גזרו", "עליה"]) ∧
    (30 ≤ n → (additional false n ≠ additional true n ↔ 30 < n)) := by
  refine ⟨by decide, ?_⟩
  simp [additional] <;> omega

theorem years (extra : Nat) :
    (inPassage «queen-helena» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context20ap1.drop 7).take 7 = ["לא", "דכולי", "עלמא", "משום", "גושה", "גזרו", "עליה"] ∧
     (words.drop 9).take 3 = ["ובה\"א", "נזיר", "בתחלה"]) ∧
    (7 + 7 + extra = 21 → extra = 7 ∧ 7 + 7 = 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheSoilAndTheSizeOfThePenalty
