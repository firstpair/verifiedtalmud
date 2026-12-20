import VerifiedTalmud.Catalog
/-! 95a:1, 95a:2–3, 95a:8, 95a:9–11, 95a:15. Compare the first and second Passover with the stage fixed to preparation or eating. The difference is confined to the meal. Distinguish an act on the offering, an expressly included accompaniment, and an unrelated household rule. Compare this scope with an intrinsic-only reading. In contrast to Isi ben Yehuda’s reading of the verses, track the Rabbis’ instruction to seek a group where possible. This tests an effort to recruit, leaving validity after the fact aside. The examples represent positive duty, a prohibition linked to a corrective act, and an unconditional prohibition. Detect the gap in an inventory containing only the first two types. The example here prefers the intrinsic rule against underdone meat over the rule concerning leaven at slaughter. Neither candidate is a meal accompaniment. -/
namespace Talmud.WhatTheSecondPassoverRepeats
open Catalog

def paragraph1 : List String := ["מתני׳", "מה", "בין", "פסח", "הראשון", "לשני", "הראשון", "אסור", "בבל", "יראה", "ובל", "ימצא", "והשני", "חמץ", "ומצה", "עמו", "בבית", "הראשון", "טעון", "הלל", "באכילתו", "והשני", "אינו", "טעון", "הלל", "באכילתו", "זה", "וזה", "טעון", "הלל", "בעשייתן", "ונאכלין", "צלי", "על", "מצה", "ומרורים", "ודוחין", "את", "השבת:"]
def paragraph2 : List String := ["גמ׳", "ת\"ר", "(במדבר", "ט,", "יב)", "ככל", "חוקת", "הפסח", "יעשו", "אותו", "במצוה", "שבגופו", "הכתוב", "מדבר"]
def paragraph3 : List String := ["מצוה", "שעל", "גופו", "מנין", "ת\"ל", "(במדבר", "ט,", "יא)", "על", "מצות", "ומרורים", "יאכלוהו", "יכול", "אפילו", "מצות", "שלא", "על", "גופו", "ת\"ל", "(במדבר", "ט,", "יב)", "ועצם", "לא", "ישברו", "בו", "מה", "שבירת", "העצם", "מיוחד", "מצוה", "שבגופו", "אף", "כל", "מצוה", "שבגופו"]
def paragraph8 : List String := ["ורבנן", "האי", "יעשו", "אותו", "מאי", "עבדי", "ליה", "מיבעי", "ליה", "שאין", "שוחטין", "את", "הפסח", "על", "היחיד", "דכמה", "דאפשר", "לאהדורי", "מהדרינן"]
def paragraph9 : List String := ["ת\"ר", "ככל", "חוקת", "הפסח", "יעשו", "אותו", "יכול", "כשם", "שהראשון", "אסור", "בבל", "יראה", "ובל", "ימצא", "כך", "שני", "אסור", "בבל", "יראה", "ובל", "ימצא", "ת\"ל", "על", "מצות", "ומרורים", "יאכלוהו"]
def paragraph10 : List String := ["ואין", "לי", "אלא", "מצות", "עשה", "מצות", "ל\"ת", "מנין", "ת\"ל", "(במדבר", "ט,", "יב)", "לא", "ישאירו", "ממנו", "עד", "בקר"]
def paragraph11 : List String := ["ואין", "לי", "אלא", "מצות", "ל\"ת", "שניתק", "לעשה", "מצות", "ל\"ת", "גמור", "מנין", "ת\"ל", "(במדבר", "ט,", "יב)", "ועצם", "לא", "ישברו", "בו", "מה", "הפרט", "מפורש", "מ\"ע", "ול\"ת", "שניתק", "לעשה", "ול\"ת", "גמור", "אף", "כל", "מ\"ע", "ול\"ת", "שניתק", "לעשה", "ול\"ת", "גמור"]
def paragraph15 : List String := ["בכלליה", "דעצם", "לא", "ישברו", "בו"]
def context95ap7 : List String := ["איסי", "בן", "יהודה", "האי", "עצם", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לאחד", "עצם", "שיש", "בו", "מוח", "ואחד", "עצם", "שאין", "בו", "מוח"]
def context95ap12 : List String := ["בכלליה", "דמצות", "ומרורים", "מאי", "קא", "מרבי", "צלי", "אש", "בפרטיה", "מאי", "ממעיט", "ליה", "השבתת", "שאור", "איפוך", "אנא", "מצוה", "דגופיה", "עדיף"]
def context95bp1 : List String := ["מאי", "קא", "מרבה", "(שמות", "יב,", "ט)", "אל", "תאכלו", "ממנו", "נא", "בפרטיה", "מאי", "קא", "ממעטי", "(שמות", "לד,", "כה)", "לא", "תשחט", "על", "חמץ", "דם", "זבחי", "איפוך", "אנא", "מצוה", "דגופיה", "עדיף:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph15

def song (second eating : Bool) := !second || !eating
def repeated (intrinsic accompanies : Bool) := intrinsic || accompanies
def preferGroup (alone canRecruit : Bool) := alone && canRecruit
def represented (positive reparable strict : Bool) := positive && reparable && strict

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((context95ap7.drop 0).take 3 = ["איסי", "בן", "יהודה"]) else
  false

theorem songAtTwoStages (e : Bool) :
    ((words.drop 17).take 14 = ["הראשון", "טעון", "הלל", "באכילתו", "והשני", "אינו", "טעון", "הלל", "באכילתו", "זה", "וזה", "טעון", "הלל", "בעשייתן"]) ∧
    (song true e ≠ song false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem intrinsicAndAccompanying (i a : Bool) :
    ((words.drop 49).take 4 = ["במצוה", "שבגופו", "הכתוב", "מדבר"] ∧
     (words.drop 61).take 4 = ["על", "מצות", "ומרורים", "יאכלוהו"]) ∧
    (repeated i a ≠ i ↔ i = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

theorem plural (s p : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 98).take 10 = ["שאין", "שוחטין", "את", "הפסח", "על", "היחיד", "דכמה", "דאפשר", "לאהדורי", "מהדרינן"]) ∧
    (preferGroup s p ≠ s ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem threeForms (p r s : Bool) :
    ((words.drop 130).take 4 = ["על", "מצות", "ומרורים", "יאכלוהו"] ∧
     (words.drop 146).take 5 = ["לא", "ישאירו", "ממנו", "עד", "בקר"] ∧
     (words.drop 166).take 4 = ["ועצם", "לא", "ישברו", "בו"]) ∧
    (represented p r s ≠ (p && r) ↔ p = true ∧ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> cases s <;> decide

theorem withinTheLastType :
    ((context95ap12.drop 16).take 3 = ["מצוה", "דגופיה", "עדיף"] ∧
     (context95bp1.drop 6).take 4 = ["אל", "תאכלו", "ממנו", "נא"] ∧
     (context95bp1.drop 17).take 6 = ["לא", "תשחט", "על", "חמץ", "דם", "זבחי"] ∧
     (words.drop 187).take 5 = ["בכלליה", "דעצם", "לא", "ישברו", "בו"]) ∧
    (repeated true false = true ∧ repeated false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatTheSecondPassoverRepeats
