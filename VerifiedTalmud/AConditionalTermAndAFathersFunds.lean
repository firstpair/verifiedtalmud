import VerifiedTalmud.Catalog
/-! 30a:1, 30a:5–6, 30a:7–8. Use the two accounts of when paternal authority ends. At a fixed time the proposed alternatives are complementary. Across two observations both grounds can occur when the status changes, motivating the further question. Compare making the vow only after the father’s death with being a nazirite alongside him. Hold the other conditions fixed. The question about rival views follows on 30b. Compare a rule for all heirs to the rule for a son in Rabbi Yoḥanan’s account. Assume an eligible fund and a sole heir, varying the other condition. -/
namespace Talmud.AConditionalTermAndAFathersFunds
open Catalog

def paragraph1 : List String := ["הא", "ברשותיה", "דאבוה", "קאים", "אלא", "דאמר", "אהא", "בשביל", "אבא", "אהא", "בשביל", "עצמי"]
def paragraph5 : List String := ["מתני׳", "האיש", "מגלח", "על", "נזירות", "אביו", "ואין", "האשה", "מגלחת", "על", "נזירות", "אביה", "כיצד", "מי", "שהיה", "אביו", "נזיר", "והפריש", "מעות", "סתומים", "על", "נזירותו", "ומת", "ואמר", "הריני", "נזיר", "על", "מנת", "שאגלח", "על", "מעות", "אבא"]
def paragraph6 : List String := ["אמר", "ר'", "יוסי", "הרי", "אלו", "יפלו", "לנדבה", "אין", "זה", "מגלח", "על", "נזירות", "אביו", "איזהו", "שמגלח", "על", "נזירות", "אביו", "מי", "שהיה", "הוא", "ואביו", "נזירים", "והפריש", "אביו", "מעות", "סתומים", "לנזירותו", "ומת", "זה", "הוא", "שמגלח", "על", "נזירות", "אביו:"]
def paragraph7 : List String := ["גמ׳", "מ\"ט", "אמר", "ר'", "יוחנן", "הלכה", "היא", "בנזיר", "פשיטא", "מאי", "למימרא", "דבן", "יורש", "את", "אביו", "בת", "לא"]
def paragraph8 : List String := ["לא", "צריכא", "דלית", "ליה", "אלא", "בת", "מהו", "דתימא", "יורשין", "גמירין", "לה"]
def context29bp11 : List String := ["בשלמא", "לרבי", "יוסי", "בר'", "יהודה", "דאמר", "עד", "שיגיע", "לעונת", "נדרים", "היינו", "דקאמר", "אם", "קטן", "אני", "אהיה", "בשביל", "אבא", "אלא", "לרבי", "דאמר", "עד", "שיביא", "שתי", "שערות", "ואם", "גדול", "אני", "אהיה", "בשביל", "עצמי"]
def context30ap4 : List String := ["אלא", "לרבי", "דאמר", "עד", "שיביא", "שתי", "שערות", "מאי", "איכא", "למימר", "אמרי", "לרבי", "ליכא", "תקנתא", "עד", "דיתיב", "דיליה", "ויתיב", "דאבוהי:"]
def context30bp1 : List String := ["קא", "משמע", "לן", "הלכה"]
def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def sources (underAuthority : Bool) := (underAuthority, !underAuthority)
def canUse (son alreadyBound undivided : Bool) := son && alreadyBound && undivided

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((context29bp11.drop 2).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rabi» then decide ((context29bp11.drop 18).take 2 = ["אלא", "לרבי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 46).take 5 = ["יוסי", "הרי", "אלו", "יפלו", "לנדבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 83).take 4 = ["יוחנן", "הלכה", "היא", "בנזיר"]) else
  false

theorem twoGrounds (a b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     (context30ap4.drop 14).take 5 = ["עד", "דיתיב", "דיליה", "ויתיב", "דאבוהי:"] ∧
     (words.drop 6).take 6 = ["אהא", "בשביל", "אבא", "אהא", "בשביל", "עצמי"]) ∧
    ((sources a).1 = true ∧ (sources b).2 = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem timing (u : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 4 = ["ומת", "ואמר", "הריני", "נזיר"] ∧
     (words.drop 62).take 5 = ["מי", "שהיה", "הוא", "ואביו", "נזירים"]) ∧
    (canUse true true u ≠ canUse true false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem soleHeir (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context30bp1.drop 0).take 4 = ["קא", "משמע", "לן", "הלכה"] ∧
     (words.drop 87).take 3 = ["פשיטא", "מאי", "למימרא"] ∧
     (words.drop 96).take 6 = ["לא", "צריכא", "דלית", "ליה", "אלא", "בת"]) ∧
    (canUse false b true ≠ b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AConditionalTermAndAFathersFunds
