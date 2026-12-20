import VerifiedTalmud.Catalog
/-! 29a:1, 29a:2, 29a:3, 29a:4. Use an ordered day index with t marking three years and one day. The strict cutoff excludes the boundary, and moving one day changes the answer only on the last qualifying day. No conversion of calendar years to fixed day counts is assumed. Hold the listed karet cases and other conditions fixed. Vary the presence of a judicial death penalty. In the eligible age case this would remove the fine, whereas karet alone leaves it in place. The response limits the enumeration to disputed lineage cases. A literal exhaustive reading and this restricted reading differ exactly for a woman outside that class who is unlisted. Other criteria stay fixed. Rav Yehuda reports Rav’s attribution to Rabbi Meir. In the two stages before adulthood the respective possibilities of sale and a fine are exclusive. Both end by adulthood under this partition. -/
namespace Talmud.ScopeOfTheListInKetubot
open Catalog

def paragraph1 : List String := ["מתני׳", "אלו", "נערות", "שיש", "להן", "קנס", "הבא", "על", "הממזרת", "ועל", "הנתינה", "ועל", "הכותית", "הבא", "על", "הגיורת", "ועל", "השבויה", "ועל", "השפחה", "שנפדו", "ושנתגיירו", "ושנשתחררו", "פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד"]
def paragraph2 : List String := ["הבא", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו", "ועל", "אחות", "אשתו", "ועל", "אשת", "אחיו", "ועל", "אשת", "אחי", "אביו", "ועל", "הנדה", "יש", "להם", "קנס", "אע\"פ", "שהן", "בהכרת", "אין", "בהן", "מיתת", "בית", "דין:"]
def paragraph3 : List String := ["גמ׳", "הני", "נערות", "פסולות", "אית", "להו", "קנס", "כשירות", "לא", "הכי", "קאמר", "אלו", "נערות", "פסולות", "שיש", "להם", "קנס", "הבא", "על", "הממזרת", "ועל", "הנתינה", "ועל", "הכותית:"]
def paragraph4 : List String := ["נערה", "אין", "קטנה", "לא", "מאן", "תנא"]
def context29ap5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "רבי", "מאיר", "היא", "דתניא", "קטנה", "מבת", "יום", "אחד", "ועד", "שתביא", "שתי", "שערות", "יש", "לה", "מכר", "ואין", "לה", "קנס", "ומשתביא", "שתי", "שערות", "ועד", "שתיבגר", "יש", "לה", "קנס", "ואין", "לה", "מכר", "דברי", "רבי", "מאיר", "שהיה", "רבי", "מאיר", "אומר", "כל", "מקום", "שיש", "מכר", "אין", "קנס", "וכל", "מקום", "שיש", "קנס", "אין", "מכר"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4

def assess (ageCase judicialDeath : Bool) := ageCase && !judicialDeath
def eligible (restricted listed : Bool) := !restricted || listed
def saleStage (minor adult : Bool) := minor && !adult
def fineStage (minor adult : Bool) := !minor && !adult

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context29ap5.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context29ap5.drop 3).take 3 = ["אמר", "רב", "רבי"]) else
  if p = «rabbi-meir» then decide ((context29ap5.drop 6).take 2 = ["מאיר", "היא"]) else
  false

theorem cutoff (d t : Nat) :
    ((words.drop 20).take 9 = ["שנפדו", "ושנתגיירו", "ושנשתחררו", "פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד"]) ∧
    ((d < t ∧ ¬ d+1 < t) ↔ d+1 = t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem penalty (a : Bool) :
    ((words.drop 50).take 11 = ["יש", "להם", "קנס", "אע\"פ", "שהן", "בהכרת", "אין", "בהן", "מיתת", "בית", "דין:"]) ∧
    (assess a false ≠ assess a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem restrictedList (r l : Bool) :
    ((words.drop 62).take 8 = ["הני", "נערות", "פסולות", "אית", "להו", "קנס", "כשירות", "לא"] ∧
     (words.drop 72).take 6 = ["אלו", "נערות", "פסולות", "שיש", "להם", "קנס"]) ∧
    (eligible r l ≠ l ↔ r = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

theorem attribution (m a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context29ap5.drop 41).take 12 = ["כל", "מקום", "שיש", "מכר", "אין", "קנס", "וכל", "מקום", "שיש", "קנס", "אין", "מכר"] ∧
     (words.drop 85).take 6 = ["נערה", "אין", "קטנה", "לא", "מאן", "תנא"]) ∧
    (¬ (saleStage m a = true ∧ fineStage m a = true) ∧ (saleStage m a || fineStage m a) = !a) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.ScopeOfTheListInKetubot
