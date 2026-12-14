import VerifiedTalmud.Catalog
/-! 52a:5–6. The flags mark yielding to it and doing so repeatedly. At first it is a spider’s thread; once indulged again and again it becomes a wagon rope (Isaiah 5:18). The Hebrew reads א"ר אסי, Rabbi Asi (rabbi-assi), where the English gives Rav Asi. The flags mark that he has seen Messiah son of Joseph slain and that God has offered him anything. David his ancestor already prophesied that life would be granted (Psalms 21:5). -/
namespace Talmud.SpiderThreadAndWagonRope
open Catalog

def paragraph5 : List String := ["א\"ר", "אסי", "יצה\"ר", "בתחילה", "דומה", "לחוט", "של", "בוכיא", "ולבסוף", "דומה", "כעבותות", "העגלה", "שנאמר", "(ישעיהו", "ה,", "יח)", "הוי", "מושכי", "העון", "בחבלי", "השוא", "וכעבות", "העגלה", "חטאה"]
def paragraph6 : List String := ["תנו", "רבנן", "משיח", "בן", "דוד", "שעתיד", "להגלות", "במהרה", "בימינו", "אומר", "לו", "הקב\"ה", "שאל", "ממני", "דבר", "ואתן", "לך", "שנאמר", "(תהלים", "ב,", "ז)", "אספרה", "אל", "חוק", "וגו'", "אני", "היום", "ילדתיך", "(תהלים", "ב,", "ח)", "שאל", "ממני", "ואתנה", "גוים", "נחלתך", "וכיון", "שראה", "משיח", "בן", "יוסף", "שנהרג", "אומר", "לפניו", "רבש\"ע", "איני", "מבקש", "ממך", "אלא", "חיים", "אומר", "לו", "חיים", "עד", "שלא", "אמרת", "כבר", "התנבא", "עליך", "דוד", "אביך", "שנאמר", "(תהלים", "כא,", "ה)", "חיים", "שאל", "ממך", "נתתה", "לו", "וגו'"]

def words : List String := paragraph5 ++ paragraph6
abbrev likeRope (yielded repeatedly : Bool) : Bool := yielded && repeatedly
abbrev asksLife (sawSlain offered : Bool) : Bool := sawSlain && offered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 3 = ["א\"ר", "אסי", "יצה\"ר"]) else
  if p = «king-david» then decide ((words.drop 83).take 2 = ["דוד", "אביך"]) else
  false

theorem textualCase (y r : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 3).take 5 = ["בתחילה", "דומה", "לחוט", "של", "בוכיא"]) ∧
    (likeRope y r = true ↔ y = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases r <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 69).take 5 = ["איני", "מבקש", "ממך", "אלא", "חיים"]) ∧
    (asksLife s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.SpiderThreadAndWagonRope
