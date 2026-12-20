import VerifiedTalmud.Catalog
/-! 47a:14–15, 47a:16–18, 47a:19. Keep the explicit rule for the meal offering fixed. Compare the two suggested readings about incense, leaving the proposed analogy undecided. Model the three explanations as alternative sufficient readings. The quantity may track the priest’s own capacity, illustrated by Rabbi Yishmael ben Kimḥit’s four kav, without determining either use of a vessel or a second scoop. For a normal three-finger grasp let capacity be the ordinary level amount. Require fullness as the lower bound and containment as the upper bound. -/
namespace Talmud.TwoHandfulsAndOneFist
open Catalog

def paragraph14 : List String := ["ת\"ר", "(ויקרא", "ו,", "ח)", "בקומצו", "שלא", "יעשה", "מדה", "לקומץ", "איבעיא", "להו", "מהו", "שיעשה", "מדה", "לחפינה"]
def paragraph15 : List String := ["התם", "הוא", "דכתיב", "בקומצו", "אבל", "הכא", "דלא", "כתיב", "בחפניו", "אלא", "(ויקרא", "טז,", "יב)", "מלא", "חפניו", "קטורת", "סמים", "דקה", "לא", "או", "דילמא", "יליף", "מלא", "מלא", "מקומצו"]
def paragraph16 : List String := ["ת\"ש", "וכך", "היתה", "מדתה", "מאי", "לאו", "שאם", "רצה", "לעשות", "מדה", "אחרת", "עושה", "לא", "ה\"ק", "וכך", "היה", "חוזר", "וחופנה", "לפנים"]
def paragraph17 : List String := ["שמעת", "מינה", "חופן", "וחוזר", "וחופן"]
def paragraph18 : List String := ["דילמא", "שאם", "רצה", "לעשות", "מדה", "עושה", "אי", "נמי", "שלא", "יחסר", "ושלא", "יותיר"]
def paragraph19 : List String := ["ת\"ר", "מלא", "קומצו", "יכול", "מבורץ", "ת\"ל", "בקומצו", "אי", "בקומצו", "יכול", "אפילו", "בראשי", "אצבעותיו", "תלמוד", "לומר", "מלא", "קומצו", "כדקמצי", "אינשי", "הא", "כיצד", "חופה", "שלש", "אצבעותיו", "על", "פיסת", "ידו", "וקומץ"]
def context47ap9 : List String := ["אמרו", "עליו", "על", "רבי", "ישמעאל", "בן", "קמחית", "שהיה", "חופן", "ארבעת", "קבין", "במלוא", "חפניו", "ואומר", "כל", "הנשים", "זרדו", "וזרד", "אימא", "עלה", "לגג", "איכא", "דאמרי", "בערסן", "וכדרבה", "בר", "יונתן", "דאמר", "רבה", "בר", "יונתן", "אמר", "רבי", "יחיאל", "ערסן", "יפה", "לחולה"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

def proxy (incense analogy : Bool) := incense && !analogy
def reading (vessel again exact : Bool) := vessel || again || exact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-kimhit» then decide ((context47ap9.drop 3).take 4 = ["רבי", "ישמעאל", "בן", "קמחית"]) else
  false

theorem commonWord (i : Bool) :
    ((words.drop 5).take 4 = ["שלא", "יעשה", "מדה", "לקומץ"] ∧
     (words.drop 34).take 6 = ["או", "דילמא", "יליף", "מלא", "מלא", "מקומצו"]) ∧
    (proxy i false ≠ proxy i true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem alternativeExplanations :
    (inPassage «rabbi-yishmael-b-kimhit» = true ∧
     (context47ap9.drop 9).take 4 = ["ארבעת", "קבין", "במלוא", "חפניו"] ∧
     (words.drop 54).take 5 = ["וכך", "היה", "חוזר", "וחופנה", "לפנים"] ∧
     (words.drop 59).take 5 = ["שמעת", "מינה", "חופן", "וחוזר", "וחופן"] ∧
     (words.drop 72).take 4 = ["שלא", "יחסר", "ושלא", "יותיר"]) ∧
    (reading true false false ∧ reading false true false ∧ reading false false true ∧ ¬reading false false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem boundByBothPhrases (capacity amount : Nat) :
    ((words.drop 79).take 2 = ["יכול", "מבורץ"] ∧
     (words.drop 86).take 3 = ["אפילו", "בראשי", "אצבעותיו"] ∧
     (words.drop 97).take 3 = ["חופה", "שלש", "אצבעותיו"]) ∧
    ((capacity ≤ amount ∧ amount ≤ capacity) ↔ amount = capacity) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoHandfulsAndOneFist
