import VerifiedTalmud.Catalog
/-! 42a:10, 42a:19, 42a:22–23, 42a:24–26, 42a:27. In Rava’s examples a child can be wrongly taken as the deceased’s son or as a paternal brother entitled to act. Either false positive suffices for the corresponding mistaken release. Use only the threshold posited in the discussion. In an abstract scale, a positive interval before remarriage leaves less than the full threshold for the second marriage. Rav Safra objects to this procedure. Read the proposed risk as an assumption inside this argument. Under identical exposure and precautions a test based on that risk cannot distinguish the two cases. In each reply the very response proposed for one household is available for the other. Model a policy depending solely on two shared factors, an answer to the first concern and care against the second. Follow the shift to prospective nursing. In Abaye’s explanation a nominal claim to support does not ensure support if making the claim itself is an obstacle. -/
namespace Talmud.WhatAWaitingPeriodDistinguishes
open Catalog

def paragraph10 : List String := ["ויוציא", "את", "אמו", "לשוק", "ויפטור", "את", "יבמתו", "לשוק"]
def paragraph19 : List String := ["ותמתין", "משהו", "ותנשא", "וכי", "מלו", "שלשה", "חדשים", "לבדקה"]
def paragraph22 : List String := ["היכא", "דקים", "לן", "דמעוברת", "היא", "תנשא", "אלמה", "תניא", "לא", "ישא", "אדם", "מעוברת", "חברו", "ומינקת", "חברו", "ואם", "נשא", "יוציא", "ולא", "יחזיר", "עולמית"]
def paragraph23 : List String := ["גזרה", "שמא", "תעשה", "עוברה", "סנדל", "אי", "הכי", "דידיה", "נמי"]
def paragraph24 : List String := ["אי", "למ\"ד", "במוך", "במוך", "ואי", "למ\"ד", "מן", "השמים", "ירחמו", "מן", "השמים", "ירחמו"]
def paragraph25 : List String := ["הכא", "נמי", "אי", "למאן", "דאמר", "במוך", "במוך", "אי", "למאן", "דאמר", "מן", "השמים", "ירחמו", "מן", "השמים", "ירחמו"]
def paragraph26 : List String := ["אלא", "משום", "דחסה", "אי", "הכי", "דידיה", "נמי", "דידיה", "חייס", "עילויה", "הכא", "נמי", "חייס", "עילויה"]
def paragraph27 : List String := ["אלא", "סתם", "מעוברת", "למניקה", "קיימא"]
def context42ap9 : List String := ["רבא", "אמר", "גזירה", "שמא", "ישא", "את", "אחותו", "מאביו", "וייבם", "אשת", "אחיו", "מאמו"]
def context42ap20 : List String := ["אמר", "רב", "ספרא", "אין", "בודקין", "את", "הנשואות", "שלא", "יתגנו", "על", "בעליהן", "ונבדקה", "בהלוכה"]
def context42bp1 : List String := ["דלמא", "איעברה", "ומעכר", "חלבה", "וקטלה", "ליה", "אי", "הכי", "דידיה", "נמי", "דידיה", "ממסמסא", "ליה", "בביצים", "וחלב", "דידה", "נמי", "ממסמסא", "ליה", "בבצים", "וחלב", "לא", "יהב", "לה", "בעל", "וליתבעיניה", "ליורשים", "אמר", "אביי", "אשה", "בושה", "לבא", "לבית", "דין", "והורגת", "את", "בנה:"]
def words : List String := paragraph10 ++ paragraph19 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27

def error (presumed actual : Bool) := presumed && !actual
def residual (risk guarded : Bool) := risk && !guarded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context42ap9.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-safra» then decide ((context42ap20.drop 0).take 3 = ["אמר", "רב", "ספרא"]) else
  if p = «abaye» then decide ((context42bp1.drop 27).take 2 = ["אמר", "אביי"]) else
  false

theorem twoMistakenReleases (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["ויוציא", "את", "אמו", "לשוק", "ויפטור", "את", "יבמתו", "לשוק"]) ∧
    ((error a false || error b false) = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem proposedExamination (gap period : Nat) :
    (inPassage «rav-safra» = true ∧
     (words.drop 11).take 5 = ["וכי", "מלו", "שלשה", "חדשים", "לבדקה"]) ∧
    (0 < gap → gap ≤ period → period - gap < period) := by
  refine ⟨by decide, ?_⟩
  omega

theorem knownPregnancy (risk g h : Bool) :
    ((words.drop 16).take 6 = ["היכא", "דקים", "לן", "דמעוברת", "היא", "תנשא"] ∧
     (words.drop 42).take 4 = ["אי", "הכי", "דידיה", "נמי"]) ∧
    (residual risk g ≠ residual risk h ↔ risk = true ∧ g ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> cases g <;> cases h <;> decide

theorem sameResponse (a b : Bool) :
    ((words.drop 50).take 5 = ["ואי", "למ\"ד", "מן", "השמים", "ירחמו"] ∧
     (words.drop 58).take 7 = ["הכא", "נמי", "אי", "למאן", "דאמר", "במוך", "במוך"] ∧
     (words.drop 84).take 4 = ["הכא", "נמי", "חייס", "עילויה"]) ∧
    ((residual true a || residual true b) = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem nursingAndRecourse (claim barrier : Bool) :
    (inPassage «abaye» = true ∧
     (context42bp1.drop 29).take 5 = ["אשה", "בושה", "לבא", "לבית", "דין"] ∧
     (words.drop 89).take 4 = ["סתם", "מעוברת", "למניקה", "קיימא"]) ∧
    ((claim && !barrier) ≠ claim ↔ claim = true ∧ barrier = true) := by
  refine ⟨by decide, ?_⟩
  cases claim <;> cases barrier <;> decide

end Talmud.WhatAWaitingPeriodDistinguishes
