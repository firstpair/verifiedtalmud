import VerifiedTalmud.Catalog
/-! 77b:11, 77b:12. In the teaching reported by Rav Shmuel bar Yehuda, the mother is already eligible for the assembly. Hold that consequence fixed for the daughter and compare the two possible priestly outcomes. Keep the father an Ammonite convert. Test the baraita as allowing the first parental combination but denying priestly eligibility when the mother is an Israelite. Rabbi Yoḥanan’s reported permission yields a conflict in exactly the latter case. -/
namespace Talmud.TheDaughterInTheReportedTeaching
open Catalog

def paragraph11 : List String := ["ובתה", "מעמוני", "כשרה", "למאי", "אילימא", "לבא", "בקהל", "השתא", "אמה", "כשרה", "היא", "מיבעיא", "אלא", "לכהונה"]
def paragraph12 : List String := ["במה", "דברים", "אמורים", "בעמוני", "ועמונית", "שנתגיירו", "אבל", "בתה", "מעמוני", "פסולה", "מאי", "בתה", "מעמוני", "אילימא", "עמוני", "שנשא", "עמונית", "היינו", "גיורת", "מכנה", "אלא", "עמוני", "שנשא", "בת", "ישראל", "א\"ל", "פוק", "תני", "לברא:"]
def context77bp9 : List String := ["כי", "אתא", "רב", "שמואל", "בר", "יהודה", "אמר", "הכי", "תנא", "קמיה", "אשה", "עמונית", "כשרה", "בנה", "מעמוני", "פסול", "ובתה", "מעמוני", "כשרה", "במה", "דברים", "אמורים", "בעמוני", "ועמונית", "שנתגיירו", "אבל", "בתה", "מעמוני", "פסולה"]
def context77bp1 : List String := ["דתני", "רבי", "זכאי", "קמיה", "דר'", "יוחנן", "(ויקרא", "כא,", "יד)", "כי", "אם", "בתולה", "מעמיו", "יקח", "אשה", "להביא", "גיורת", "מכנה", "שהיא", "כשרה", "לכהונה", "ואמר", "ליה", "אני", "שונה", "עמיו", "מעמיו", "להביא", "בתולה", "הבאה", "מב'", "עממין", "ואת", "אמרת", "גיורת", "מכנה", "ותו", "לא"]
def context77ap8 : List String := ["אמר", "עולא", "א\"ר", "יוחנן", "בת", "גר", "עמוני", "כשרה", "לכהונה", "א\"ל", "רבא", "בר", "עולא", "לעולא", "כמאן", "אי", "כר'", "יהודה", "הא", "אמר", "בת", "גר", "זכר", "כבת", "חלל", "זכר", "ואי", "כרבי", "יוסי", "פשיטא", "הא", "אמר", "אף", "גר", "שנשא", "גיורת", "בתו", "כשרה", "לכהונה"]
def words : List String := paragraph11 ++ paragraph12

def status (assembly priesthood : Bool) := (assembly, priesthood)

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((context77bp9.drop 2).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  if p = «rabbi-zakkai» then decide ((context77bp1.drop 0).take 3 = ["דתני", "רבי", "זכאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context77bp1.drop 5).take 1 = ["יוחנן"]) else
  false

theorem whichQuestion (a b : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rabbi-zakkai» = true ∧
     (context77bp9.drop 10).take 9 = ["אשה", "עמונית", "כשרה", "בנה", "מעמוני", "פסול", "ובתה", "מעמוני", "כשרה"] ∧
     (words.drop 3).take 11 = ["למאי", "אילימא", "לבא", "בקהל", "השתא", "אמה", "כשרה", "היא", "מיבעיא", "אלא", "לכהונה"]) ∧
    ((status true a).1 = (status true b).1 ∧ (status true a ≠ status true b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem rejectionOfTheReport (israeliteMother : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-zakkai» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (context77ap8.drop 4).take 5 = ["בת", "גר", "עמוני", "כשרה", "לכהונה"] ∧
     (words.drop 34).take 9 = ["אלא", "עמוני", "שנשא", "בת", "ישראל", "א\"ל", "פוק", "תני", "לברא:"]) ∧
    (status true (!israeliteMother) ≠ status true true ↔ israeliteMother = true) := by
  refine ⟨by decide, ?_⟩
  cases israeliteMother <;> decide

end Talmud.TheDaughterInTheReportedTeaching
