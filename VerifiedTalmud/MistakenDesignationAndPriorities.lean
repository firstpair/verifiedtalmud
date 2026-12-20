import VerifiedTalmud.Catalog
import VerifiedTalmud.WhatThePreparationShows
/-! 49a:11–12, 49a:13, 49a:16, 49a:23. In Rabbi Zeira’s challenge using Rabbi Shimon, a deliberate reassignment would defeat the proposed defense by appearance. Compare the earlier preparation criterion under a fixed incorrect designation. Abaye allows the knowing case using Rava’s distinction. With a visible contradiction, credit here holds for either state of knowledge, so this observation cannot settle the premise concerning error. Hold the altar already inaugurated and the omission fixed. Compare the unqualified rule with Rabbi Shimon’s later distinction for deliberate omission. Rav Ḥisda cites the mishna to Rabbi Ḥiyya bar Avin. For today’s additional offering and tomorrow’s daily one, model enough for just one. Either allocation meets independence. Abaye distinguishes a priority instruction from a condition of validity. -/
namespace Talmud.MistakenDesignationAndPriorities
open Catalog

def paragraph11 : List String := ["אבל", "בזבחים", "אינו", "כן", "שחיטה", "אחת", "לכולן", "קבלה", "אחת", "לכולן", "זריקה", "אחת", "לכולן"]
def paragraph12 : List String := ["היכי", "דמי", "אילימא", "דידע", "דמחבת", "היא", "וקא", "קמיץ", "לה", "לשום", "מרחשת", "כי", "מעשיה", "מוכיחין", "מאי", "הוי", "הא", "מיעקר", "קא", "עקיר", "לה"]
def paragraph13 : List String := ["אלא", "לאו", "דכסבור", "מרחשת", "היא", "וקא", "קמיץ", "לה", "לשום", "מרחשת", "וטעה", "דהכא", "הוא", "דמעשיה", "מוכיחין", "עליה", "הא", "בעלמא", "עקירה", "בטעות", "הויא", "עקירה"]
def paragraph16 : List String := ["מתני׳", "התמידין", "אין", "מעכבין", "את", "המוספין", "ולא", "המוספין", "מעכבין", "את", "התמידין", "ולא", "המוספין", "מעכבין", "זה", "את", "זה", "לא", "הקריבו", "כבש", "בבוקר", "יקריבו", "בין", "הערבים"]
def paragraph23 : List String := ["אמר", "ליה", "תניתוה", "התמידין", "אין", "מעכבין", "את", "המוספין", "ולא", "המוספין", "מעכבין", "את", "התמידין", "ולא", "(את)", "המוספין", "מעכבין", "זה", "את", "זה"]
def context49ap9 : List String := ["מתיב", "ר'", "זירא", "ר'", "שמעון", "אומר", "כל", "מנחות", "שנקמצו", "שלא", "לשמן", "כשרות", "ועלו", "לבעלים", "לשום", "חובה"]
def context49ap14 : List String := ["אמר", "ליה", "אביי", "לעולם", "דידע", "דמחבת", "היא", "וקא", "קמיץ", "לה", "לשום", "מרחשת"]
def context49ap15 : List String := ["ודקא", "אמרת", "כי", "מעשיה", "מוכיחין", "עליה", "מאי", "הוי", "רבא", "לטעמיה", "דאמר", "רבא", "מחשבה", "דלא", "מינכרא", "פסל", "רחמנא", "מחשבה", "דמינכרא", "לא", "פסל", "רחמנא:"]
def context49ap20 : List String := ["גמ׳", "בעא", "מיניה", "ר'", "חייא", "בר", "אבין", "מרב", "חסדא", "ציבור", "שאין", "להן", "תמידין", "ומוספין", "אי", "זה", "מהן", "קודם"]
def context49ap10 : List String := ["שאין", "המנחות", "דומות", "לזבחים", "שהקומץ", "מחבת", "לשום", "מרחשת", "מעשיה", "מוכיחין", "עליה", "שהיא", "מחבת", "חרבה", "לשום", "בלולה", "מעשיה", "מוכיחין", "עליה", "שהיא", "חרבה"]
def context49ap17 : List String := ["אמר", "ר'", "שמעון", "אימתי", "בזמן", "שהיו", "אנוסין", "או", "שוגגין", "אבל", "אם", "היו", "מזידין", "ולא", "הקריבו", "כבש", "בבוקר", "לא", "יקריבו", "בין", "הערבים"]
def context49ap22 : List String := ["אלא", "תמידין", "דלמחר", "ומוספין", "דהאידנא", "תמידין", "עדיפי", "שכן", "תדיר", "או", "דלמא", "מוספין", "עדיפי", "דהוו", "להו", "מקודש"]
def context49bp2 : List String := ["אלא", "לאו", "דלמחר", "וקתני", "אין", "מעכבין", "זה", "את", "זה", "אלמא", "כי", "הדדי", "נינהו"]
def context49bp3 : List String := ["אמר", "ליה", "אביי", "לעולם", "דאית", "להו", "ולקדם", "ודקא", "קשיא", "לך", "שלא", "יהא", "דבר", "קודם", "מצוה", "בעלמא", "הוא"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph23

open WhatThePreparationShows
def challenged (knows clear : Bool) := !knows && clear
def evening (shimon deliberate : Bool) := !shimon || !deliberate
def possible (daily : Bool) := (daily,!daily)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context49ap9.drop 0).take 3 = ["מתיב", "ר'", "זירא"]) else
  if p = «shimon-bar-yochai» then decide ((context49ap9.drop 4).take 2 = ["שמעון", "אומר"]) else
  if p = «abaye» then decide ((context49ap14.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rava» then decide ((context49ap15.drop 10).take 2 = ["דאמר", "רבא"]) else
  if p = «rav-hiyya-b-avin» then decide ((context49ap20.drop 4).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-chisda» then decide ((context49ap20.drop 7).take 2 = ["מרב", "חסדא"]) else
  false

theorem knowingChange (k v : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context49ap10.drop 8).take 5 = ["מעשיה", "מוכיחין", "עליה", "שהיא", "מחבת"] ∧
     (words.drop 4).take 9 = ["שחיטה", "אחת", "לכולן", "קבלה", "אחת", "לכולן", "זריקה", "אחת", "לכולן"] ∧
     (words.drop 29).take 5 = ["הא", "מיעקר", "קא", "עקיר", "לה"]) ∧
    (challenged k v ≠ outcome true v ↔ k = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases v <;> decide

theorem mistake (k : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context49ap15.drop 17).take 5 = ["מחשבה", "דמינכרא", "לא", "פסל", "רחמנא:"] ∧
     (words.drop 34).take 5 = ["אלא", "לאו", "דכסבור", "מרחשת", "היא"] ∧
     (words.drop 50).take 6 = ["הא", "בעלמא", "עקירה", "בטעות", "הויא", "עקירה"]) ∧
    (outcome true true = true ∧ (challenged k true = outcome true true ↔ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem eveningRule (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context49ap17.drop 9).take 12 = ["אבל", "אם", "היו", "מזידין", "ולא", "הקריבו", "כבש", "בבוקר", "לא", "יקריבו", "בין", "הערבים"] ∧
     (words.drop 73).take 7 = ["לא", "הקריבו", "כבש", "בבוקר", "יקריבו", "בין", "הערבים"]) ∧
    (evening true d ≠ evening false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem priority :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (context49ap22.drop 1).take 4 = ["תמידין", "דלמחר", "ומוספין", "דהאידנא"] ∧
     (context49bp2.drop 9).take 4 = ["אלמא", "כי", "הדדי", "נינהו"] ∧
     (context49bp3.drop 14).take 3 = ["מצוה", "בעלמא", "הוא"] ∧
     (words.drop 83).take 10 = ["התמידין", "אין", "מעכבין", "את", "המוספין", "ולא", "המוספין", "מעכבין", "את", "התמידין"]) ∧
    (possible true ≠ possible false ∧ (possible true).1 = true ∧ (possible false).2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MistakenDesignationAndPriorities
