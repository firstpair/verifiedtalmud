import VerifiedTalmud.Catalog
/-! 78b:1–2. Enough to write two letters. Enough to paint one eye. In the same list Rabbi Yehuda (bar Il’ai) gives a different measure for potter’s clay. -/
namespace Talmud.InkForTwoLettersKohlForOneEye
open Catalog

def paragraph1 : List String := ["נייר", "מחוק", "כדי", "לכרוך", "על", "צלוחית", "קטנה", "של", "פלייטון", "עור", "כדי", "לעשות", "קמיע", "(דוכסוסטוס", "כדי", "לכתוב", "מזוזה)", "קלף", "כדי", "לכתוב", "עליו", "פרשה", "קטנה", "שבתפילין", "שהיא", "שמע", "ישראל", "דיו", "כדי", "לכתוב", "ב'", "אותיות"]
def paragraph2 : List String := ["כחול", "כדי", "לכחול", "עין", "אחת", "דבק", "כדי", "ליתן", "בראש", "השפשף", "זפת", "וגפרית", "כדי", "לעשות", "נקב", "שעוה", "כדי", "ליתן", "על", "פי", "נקב", "קטן", "חרסית", "כדי", "לעשות", "פי", "כור", "של", "צורפי", "זהב", "רבי", "יהודה", "אומר", "כדי", "לעשות", "פיטפוט", "סובין", "כדי", "ליתן", "על", "פי", "כור", "של", "צורפי", "זהב", "סיד", "כדי", "לסוד", "קטנה", "שבבנות", "ר'", "יהודה", "אומר", "כדי", "לעשות", "כלכל", "רבי", "נחמיה", "אומר", "כדי", "לסוד", "אונדפי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableInk (letters : Nat) : Prop := 2 ≤ letters
abbrev liableKohl (eyes : Nat) : Prop := 1 ≤ eyes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 62).take 4 = ["רבי", "יהודה", "אומר", "כדי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 5 = ["דיו", "כדי", "לכתוב", "ב'", "אותיות"]) ∧
    (liableInk 2 ∧ ¬ liableInk 1 ∧ (liableInk n ↔ 1 < n)) := by
  refine ⟨by decide, ?_⟩
  unfold liableInk
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 5 = ["כחול", "כדי", "לכחול", "עין", "אחת"]) ∧
    (liableKohl 1 ∧ ¬ liableKohl 0 ∧ (liableKohl n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  unfold liableKohl
  omega

end Talmud.InkForTwoLettersKohlForOneEye
