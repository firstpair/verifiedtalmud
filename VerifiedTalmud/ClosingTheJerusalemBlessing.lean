import VerifiedTalmud.Catalog
/-! 49a:14–15. The first flag marks an opening about Jerusalem. The second marks Rav Naḥman’s view, which allows that closing after either opening. Count covenant, Torah and kingship, as Rav Ḥananel reports in Rav’s name. -/
namespace Talmud.ClosingTheJerusalemBlessing
open Catalog

def paragraph14 : List String := ["א\"ר", "ששת", "פתח", "ברחם", "על", "עמך", "ישראל", "חותם", "במושיע", "ישראל", "פתח", "ברחם", "על", "ירושלים", "חותם", "בבונה", "ירושלים", "ורב", "נחמן", "אמר", "אפי'", "פתח", "ברחם", "על", "ישראל", "חותם", "בבונה", "ירושלים", "משום", "שנאמר", "(תהלים", "קמז,", "ב)", "בונה", "ירושלים", "ה'", "נדחי", "ישראל", "יכנס", "אימתי", "בונה", "ירושלים", "ה'", "בזמן", "שנדחי", "ישראל", "יכנס"]
def paragraph15 : List String := ["אמר", "ליה", "רבי", "זירא", "לרב", "חסדא", "ניתי", "מר", "ונתני", "אמר", "ליה", "ברכת", "מזונא", "לא", "גמרינא", "ותנויי", "מתנינ'", "אמר", "ליה", "מאי", "האי", "אמר", "ליה", "דאקלעי", "לבי", "ריש", "גלותא", "ובריכי", "ברכת", "מזונא", "וזקפי", "רב", "ששת", "לקועיה", "עלי", "כחויא", "ואמאי", "דלא", "אמרי", "לא", "ברית", "ולא", "תורה", "ולא", "מלכות", "ואמאי", "לא", "אמרת", "כדרב", "חננאל", "אמר", "רב", "דאמר", "רב", "חננאל", "אמר", "רב", "לא", "אמר", "ברית", "ותורה", "ומלכות", "יצא", "ברית", "לפי", "שאינה", "בנשים", "תורה", "ומלכות", "לפי", "שאינן", "לא", "בנשים", "ולא", "בעבדים", "ואת", "שבקת", "כל", "הני", "תנאי", "ואמוראי", "ועבדת", "כרב:"]

def words : List String := paragraph14 ++ paragraph15
abbrev closesWithJerusalem (opensWithJerusalem nahmanView : Bool) := opensWithJerusalem || nahmanView

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["ששת", "פתח"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-zera» then decide ((words.drop 49).take 2 = ["רבי", "זירא"]) else
  if p = «rav-chisda» then decide ((words.drop 51).take 2 = ["לרב", "חסדא"]) else
  if p = «rav-chananel» then decide ((words.drop 100).take 2 = ["רב", "חננאל"]) else
  if p = «rav» then decide ((words.drop 97).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 3 = ["חותם", "בבונה", "ירושלים"]) ∧
    (closesWithJerusalem false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (b t m : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 86).take 6 = ["לא", "ברית", "ולא", "תורה", "ולא", "מלכות"]) ∧
    (b = 1 → t = 1 → m = 1 → b + t + m = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ClosingTheJerusalemBlessing
