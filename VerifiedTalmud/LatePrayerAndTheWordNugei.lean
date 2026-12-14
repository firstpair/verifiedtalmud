import VerifiedTalmud.Catalog
/-! 28a:18–19. Prayer 1 is the additional prayer, whose time ends after seven hours; nugei is read, as Rav Yosef renders it, as destruction. Rabbi Yehoshua ben Levi, named here only by the abbreviation אריב"ל, is not linked. Prayer 0 is the morning prayer, whose time ends after four hours; there nugei is read as sorrow. Rav Naḥman bar Yitzḥak brings another verse for the same reading. -/
namespace Talmud.LatePrayerAndTheWordNugei
open Catalog

def paragraph18 : List String := ["אריב\"ל", "כל", "המתפלל", "תפלה", "של", "מוספין", "לאחר", "שבע", "שעות", "לר'", "יהודה", "עליו", "הכתוב", "אומר", "(צפניה", "ג,", "יח)", "נוגי", "ממועד", "אספתי", "ממך", "היו", "מאי", "משמע", "דהאי", "נוגי", "לישנא", "דתברא", "הוא", "כדמתרגם", "רב", "יוסף", "תברא", "אתי", "על", "שנאיהון", "דבית", "ישראל", "על", "דאחרו", "זמני", "מועדיא", "דבירושלים"]
def paragraph19 : List String := ["א\"ר", "אלעזר", "כל", "המתפלל", "תפלה", "של", "שחרית", "לאחר", "ארבע", "שעות", "לר'", "יהודה", "עליו", "הכתוב", "אומר", "נוגי", "ממועד", "אספתי", "ממך", "היו", "מאי", "משמע", "דהאי", "נוגי", "לישנא", "דצערא", "הוא", "דכתיב", "(תהלים", "קיט,", "כח)", "דלפה", "נפשי", "מתוגה", "רב", "נחמן", "בר", "יצחק", "אמר", "מהכא", "(איכה", "א,", "ד)", "בתולותיה", "נוגות", "והיא", "מר", "לה"]

def words : List String := paragraph18 ++ paragraph19
abbrev deadline (prayer : Nat) : Nat := if prayer = 0 then 4 else 7
abbrev late (prayer hour : Nat) : Bool := decide (hour > deadline prayer)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 3 = ["כדמתרגם", "רב", "יוסף"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 43).take 4 = ["א\"ר", "אלעזר", "כל", "המתפלל"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 77).take 6 = ["רב", "נחמן", "בר", "יצחק", "אמר", "מהכא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 6 = ["תפלה", "של", "מוספין", "לאחר", "שבע", "שעות"]) ∧
    (late 1 8 = true ∧ late 1 7 = false ∧ late 0 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 47).take 6 = ["תפלה", "של", "שחרית", "לאחר", "ארבע", "שעות"]) ∧
    (late 0 5 = true ∧ late 0 4 = false ∧ late 1 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LatePrayerAndTheWordNugei
