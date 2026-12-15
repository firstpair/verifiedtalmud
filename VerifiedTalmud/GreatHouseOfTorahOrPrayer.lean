import VerifiedTalmud.Catalog
/-! 27a:2–4. The flags mark whether a disputant reads it as Torah and whether as prayer. Of Rabbi Yochanan and Rabbi Yehoshua ben Levi each holds exactly one reading. Elisha is cited for the prayer reading. The flags mark that the building is a synagogue and that it becomes a study hall. He permits converting a synagogue into a study hall, which fits his ranking Torah above prayer; converting it to something else is not permitted by this ruling. -/
namespace Talmud.GreatHouseOfTorahOrPrayer
open Catalog

def paragraph2 : List String := ["דרש", "בר", "קפרא", "מאי", "דכתיב", "(מלכים", "ב", "כה,", "ט)", "וישרף", "את", "בית", "ה'", "ואת", "בית", "המלך", "ואת", "כל", "בתי", "ירושלם", "ואת", "כל", "בית", "גדול", "שרף", "באש", "בית", "ה'", "זה", "בהמ\"ק", "בית", "המלך", "אלו", "פלטרין", "של", "מלך", "ואת", "כל", "בתי", "ירושלם", "כמשמען", "ואת", "כל", "בית", "גדול", "שרף", "באש", "ר'", "יוחנן", "ור'", "יהושע", "בן", "לוי", "חד", "אמר", "מקום", "שמגדלין", "בו", "תורה", "וחד", "אמר", "מקום", "שמגדלין", "בו", "תפלה"]
def paragraph3 : List String := ["מ\"ד", "תורה", "דכתיב", "(ישעיהו", "מב,", "כא)", "ה'", "חפץ", "למען", "צדקו", "יגדיל", "תורה", "ויאדיר", "ומ\"ד", "תפלה", "דכתיב", "(מלכים", "ב", "ח,", "ד)", "ספרה", "נא", "הגדולות", "אשר", "עשה", "אלישע", "ואלישע", "דעבד", "ברחמי", "הוא", "דעבד"]
def paragraph4 : List String := ["תסתיים", "דר'", "יהושע", "בן", "לוי", "הוא", "דאמר", "מקום", "שמגדלין", "בו", "תורה", "דאמר", "ר'", "יהושע", "בן", "לוי", "בית", "הכנסת", "מותר", "לעשותו", "בית", "המדרש", "ש\"מ:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev disputeShape (torahView prayerView : Bool) : Bool := torahView != prayerView
abbrev mayConvert (fromSynagogue toStudyHall : Bool) : Bool := !fromSynagogue || toStudyHall

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 0).take 3 = ["דרש", "בר", "קפרא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 3 = ["ר'", "יוחנן", "ור'"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 107).take 5 = ["דאמר", "ר'", "יהושע", "בן", "לוי"]) else
  if p = «elisha» then decide ((words.drop 91).take 2 = ["ואלישע", "דעבד"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 53).take 12 = ["חד", "אמר", "מקום", "שמגדלין", "בו", "תורה", "וחד", "אמר", "מקום", "שמגדלין", "בו", "תפלה"]) ∧
    (disputeShape true false = true ∧ disputeShape p p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 112).take 6 = ["בית", "הכנסת", "מותר", "לעשותו", "בית", "המדרש"]) ∧
    (mayConvert true true = true ∧ mayConvert true false = false ∧ mayConvert false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GreatHouseOfTorahOrPrayer
