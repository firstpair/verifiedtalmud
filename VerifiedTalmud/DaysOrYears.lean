import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DaysOrYears
open Catalog
set_option autoImplicit false

/- Abstract predicates, without turning "many days" into a
   prescribed number of days or asserting a lifespan. -/
def reply (speaker : Person) (days years blessing : Prop) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ days ∧ (blessing → years)

def attribution10 : List String := ["אמר", "ר\"ש", "בן", "פזי", "א\"ר", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "כל", "המוריד", "דמעות", "על", "אדם", "כשר", "הקב\"ה", "סופרן", "ומניחן", "בבית", "גנזיו", "שנאמר", "(תהלים", "נו,", "ט)", "נודי", "ספרתה", "אתה", "שימה", "דמעתי", "בנאדך", "הלא", "בספרתך", "א\"ר", "יהודה", "אמר", "רב", "כל", "המתעצל", "בהספדו", "של", "חכם", "ראוי", "לקוברו", "בחייו", "שנאמר", "(יהושע", "כד,", "ל)", "ויקברו", "אותו", "בגבול", "נחלתו", "בתמנת", "סרח", "אשר", "בהר", "אפרים", "מצפון", "להר", "געש", "מלמד", "שרגש", "עליהן", "הר", "להורגן", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "המתעצל", "בהספדו", "של", "חכם", "אינו", "מאריך", "ימים", "מדה", "כנגד", "מדה", "שנאמר", "(ישעיהו", "כז,", "ח)", "בסאסאה", "בשלחה", "תריבנה"]
def attribution11 : List String := ["איתיביה", "ר'", "חייא", "בר", "אבא", "לר'", "יוחנן", "(יהושע", "כד,", "לא)", "ויעבדו", "העם", "את", "ה'", "כל", "ימי", "יהושע", "וכל", "ימי", "הזקנים", "אשר", "האריכו", "ימים", "אחרי", "יהושע", "א\"ל", "בבלאי", "ימים", "האריכו", "שנים", "לא", "האריכו", "אלא", "מעתה", "(דברים", "יא,", "כא)", "למען", "ירבו", "ימיכם", "וימי", "בניכם", "ימים", "ולא", "שנים", "ברכה", "שאני"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((attribution10.drop 1).take 3 = ["ר\"ש", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution10.drop 5).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((attribution10.drop 9).take 2 = ["בר", "קפרא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution10.drop 35).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((attribution10.drop 37).take 2 = ["רב", "כל"]) else
  if p = «isaiah» then decide ((attribution10.drop 85).take 3 = ["(ישעיהו", "כז,", "ח)"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution11.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «joshua» then decide ((attribution11.drop 15).take 2 = ["ימי", "יהושע"]) else
  false

theorem elders (b : Prop) :
    (participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «isaiah» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «joshua» = true) ∧
    (reply «rabbi-yochanan-b-napacha» True False b ↔ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [reply]

theorem implication_needed (d y : Prop) (h : reply «rabbi-yochanan-b-napacha» d y False) :
    (participant «joshua» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((d → y) ↔ y) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun f => f h.2.1,fun v _ => v⟩

theorem contextual (d y : Prop) (h : reply «rabbi-yochanan-b-napacha» d y False)
    (short : ¬y) :
    (participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «isaiah» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «joshua» = true) ∧
    ((∃ years, reply «rabbi-yochanan-b-napacha» d years True) ∧
    ¬∃ years, (years ↔ y) ∧ reply «rabbi-yochanan-b-napacha» d years True) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact ⟨True,rfl,h.2.1,fun _ => trivial⟩
  · rintro ⟨_,eq,a⟩
    exact short (eq.mp (a.2.2 trivial))

end Talmud.DaysOrYears
