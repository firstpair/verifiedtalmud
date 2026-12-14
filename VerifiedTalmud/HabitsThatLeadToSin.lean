import VerifiedTalmud.Catalog
/-! 20a:10–11. One concerns vows, two concern company with an ignoramus (an ordinary one and a priest) and one concerns conversation with a woman. The first flag marks one’s wife and the second that she is a menstruating woman. Rabbi Aḥa son of Rabbi Yoshiya, who states the warning, is not linked: the catalog has a Rabbi Aḥai bar Yoshiya, possibly the same man, under a different spelling. -/
namespace Talmud.HabitsThatLeadToSin
open Catalog

def paragraph10 : List String := ["וחכמים", "אומרים", "פותחין", "לו", "פתח", "כו':", "תנא", "לעולם", "אל", "תהי", "רגיל", "בנדרים", "שסופך", "למעול", "בשבועות", "ואל", "תהי", "רגיל", "אצל", "עם", "הארץ", "שסופך", "להאכילך", "טבלים", "אל", "תהי", "רגיל", "אצל", "כהן", "עם", "הארץ", "שסופך", "להאכילך", "תרומה", "ואל", "תרבה", "שיחה", "עם", "האשה", "שסופך", "לבוא", "לידי", "ניאוף"]
def paragraph11 : List String := ["רבי", "אחא", "ברבי", "יאשיה", "אומר", "כל", "הצופה", "בנשים", "סופו", "בא", "לידי", "עבירה", "וכל", "המסתכל", "בעקבה", "של", "אשה", "הויין", "לו", "בנים", "שאינן", "מהוגנין", "אמר", "רב", "יוסף", "ובאשתו", "נדה", "אמר", "רבי", "שמעון", "בן", "לקיש", "עקבה", "דקתני", "במקום", "הטינופת", "שהוא", "מכוון", "כנגד", "העקב"]

def words : List String := paragraph10 ++ paragraph11
abbrev warnings (vows company talk : Nat) : Nat := vows + company + talk
abbrev forbiddenGaze (isWife niddah : Bool) := !isWife || niddah

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 65).take 4 = ["אמר", "רב", "יוסף", "ובאשתו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 70).take 5 = ["אמר", "רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (v c t : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 8 = ["לעולם", "אל", "תהי", "רגיל", "בנדרים", "שסופך", "למעול", "בשבועות"]) ∧
    (v = 1 → c = 2 → t = 1 → warnings v c t = 4) := by
  refine ⟨by decide, ?_⟩
  unfold warnings
  omega

theorem consequence (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 68).take 2 = ["ובאשתו", "נדה"]) ∧
    (forbiddenGaze true n = n ∧ forbiddenGaze false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HabitsThatLeadToSin
