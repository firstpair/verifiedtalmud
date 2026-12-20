import VerifiedTalmud.Catalog
/-! 42a:6–7, 42a:8, 42a:9–10, 42a:11–12, 42a:16, 42a:17. In Abaye’s comparison of the two sources, suppose an entire grant is at least as effective as divided wording. Then failure even for the stronger form entails failure for the weaker. This motivates reading the last clause as a specification. Read the clauses as contrasting formulations instead. With no second document, naming halves distinguishes the wording from the entire grant even when the outcomes coincide. Formalize the alternative resolution by number of deeds. Neither separate deeds with divided wording nor a single deed giving everything passes the proposed test. In the objection a prior grant prevents the second taking but leaves the first effective. Whether simultaneous or successive the proposed explanation fails to give two negative outcomes. Compare recipients for the amount assigned by the day of injury. The total stays fixed and a positive payment switches recipients. The text excludes extending this device to personal status. The continuation gives the other half of the ransom to the heirs and distinguishes permanent loss. Keep the two bases separate. For positive halves the resulting pair cannot equal either one-day allocation. -/
namespace Talmud.TwoGrantsAndAlternatingDays
open Catalog

def paragraph6 : List String := ["והא", "מדקתני", "סיפא", "ואם", "אמר", "חצי", "חצי", "לא", "קנו", "מכלל", "דרישא", "דאמר", "כולו", "פרושי", "קא", "מפרש", "אף", "עצמן", "לא", "קנו", "כיצד", "כגון", "דאמר", "חצי", "חצי"]
def paragraph7 : List String := ["הכי", "נמי", "מסתברא", "דאי", "ס\"ד", "רישא", "דאמר", "כולו", "השתא", "אמר", "כולו", "לא", "קנו", "אמר", "חצי", "חצי", "מיבעיא"]
def paragraph8 : List String := ["אי", "משום", "הא", "לא", "איריא", "תנא", "סיפא", "לגלויי", "רישא", "שלא", "תאמר", "רישא", "דאמר", "חצי", "חצי", "אבל", "אמר", "כולו", "קנו", "תנא", "סיפא", "דאמר", "חצי", "חצי", "מכלל", "דרישא", "דאמר", "כולו", "ואפ\"ה", "לא", "קנו"]
def paragraph9 : List String := ["ואיבעית", "אימא", "לא", "קשיא", "כאן", "בשטר", "אחד", "כאן", "בשני", "שטרות"]
def paragraph10 : List String := ["בשטר", "אחד", "מאי", "איריא", "חצי", "חצי", "אפי'", "אמר", "כולו", "נמי", "לא", "קנו", "ה\"נ", "קאמר", "אף", "עצמן", "לא", "קנו", "בד\"א", "בשטר", "אחד", "אבל", "בשני", "שטרות", "קנו", "ואם", "אמר", "חצי", "חצי", "אף", "בשני", "שטרות", "נמי", "לא", "קנו"]
def paragraph11 : List String := ["ואיבעית", "אימא", "ל\"ק", "כאן", "בבת", "אחת", "כאן", "בזה", "אחר", "זה"]
def paragraph12 : List String := ["בשלמא", "בתרא", "לא", "קני", "דהא", "קני", "ליה", "קמא", "אלא", "קמא", "ליקני", "נפשיה", "ולקנייה", "לחבריה", "אלא", "מחוורתא", "כדשנינן", "מעיקרא"]
def paragraph16 : List String := ["נגחו", "שור", "יום", "של", "רבו", "לרבו", "יום", "של", "עצמו", "לעצמו", "אלא", "מעתה", "יום", "של", "רבו", "ישא", "שפחה", "יום", "של", "עצמו", "ישא", "בת", "חורין", "איסורא", "לא", "קאמרינן"]
def paragraph17 : List String := ["ת\"ש", "המית", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "נותן", "חצי", "קנס", "לרבו"]
def context42ap3 : List String := ["אמר", "ליה", "אביי", "ובכולו", "לא", "פליגי", "והתני", "חדא", "הכותב", "נכסיו", "לשני", "עבדיו", "קנו", "ומשחררין", "זה", "את", "זה", "ותניא", "אידך", "האומר", "כל", "נכסי", "נתונין", "לפלוני", "ופלוני", "עבדיי", "אף", "עצמם", "לא", "קנו"]
def context42ap5 : List String := ["לא", "אידי", "ואידי", "רבנן", "הא", "דאמר", "כולו", "הא", "דאמר", "חצי", "חצי"]
def context42bp1 : List String := ["וחצי", "כופר", "ליורשיו", "אמאי", "הכי", "נמי", "לימא", "יום", "של", "רבו", "לרבו", "יום", "של", "עצמו", "לעצמו", "שאני", "הכא", "דקא", "כליא", "קרנא"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph16 ++ paragraph17

def transfers (twoDeeds entire : Bool) := twoDeeds && entire
def temporal (simultaneous : Bool) := (true,simultaneous)
def payment (ownerDay : Bool) (amount : Nat) :=
  if ownerDay then (amount,0) else (0,amount)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context42ap3.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem specification (half allGranted : Bool) :
    (inPassage «abaye» = true ∧
     (context42ap5.drop 4).take 7 = ["הא", "דאמר", "כולו", "הא", "דאמר", "חצי", "חצי"] ∧
     (words.drop 13).take 3 = ["פרושי", "קא", "מפרש"] ∧
     (words.drop 20).take 5 = ["כיצד", "כגון", "דאמר", "חצי", "חצי"] ∧
     (words.drop 33).take 9 = ["השתא", "אמר", "כולו", "לא", "קנו", "אמר", "חצי", "חצי", "מיבעיא"]) ∧
    ((half = true → allGranted = true) → allGranted = false → half = false) := by
  refine ⟨by decide, ?_⟩
  cases half <;> cases allGranted <;> decide

theorem marker (d : Bool) :
    ((words.drop 47).take 4 = ["תנא", "סיפא", "לגלויי", "רישא"] ∧
     (words.drop 66).take 4 = ["מכלל", "דרישא", "דאמר", "כולו"]) ∧
    ((transfers d true = transfers d false ↔ d = false) ∧ transfers false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem documents (separate entire : Bool) :
    ((words.drop 77).take 6 = ["כאן", "בשטר", "אחד", "כאן", "בשני", "שטרות"] ∧
     (words.drop 104).take 14 = ["אבל", "בשני", "שטרות", "קנו", "ואם", "אמר", "חצי", "חצי", "אף", "בשני", "שטרות", "נמי", "לא", "קנו"]) ∧
    (transfers separate entire = true ↔ separate = true ∧ entire = true) := by
  refine ⟨by decide, ?_⟩
  cases separate <;> cases entire <;> decide

theorem sequence (s : Bool) :
    ((words.drop 121).take 7 = ["כאן", "בבת", "אחת", "כאן", "בזה", "אחר", "זה"] ∧
     (words.drop 136).take 6 = ["אלא", "קמא", "ליקני", "נפשיה", "ולקנייה", "לחבריה"]) ∧
    (temporal s ≠ (false,false) ∧ temporal false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem injury (n : Nat) :
    ((words.drop 148).take 8 = ["יום", "של", "רבו", "לרבו", "יום", "של", "עצמו", "לעצמו"] ∧
     (words.drop 169).take 3 = ["איסורא", "לא", "קאמרינן"]) ∧
    ((payment true n).1 + (payment true n).2 = (payment false n).1 + (payment false n).2 ∧ (payment true n ≠ payment false n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  simp [payment] <;> omega

theorem permanentLoss (fineHalf ransomHalf n : Nat) :
    ((context42bp1.drop 0).take 3 = ["וחצי", "כופר", "ליורשיו"] ∧
     (context42bp1.drop 15).take 5 = ["שאני", "הכא", "דקא", "כליא", "קרנא"] ∧
     (words.drop 173).take 11 = ["המית", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "נותן", "חצי", "קנס", "לרבו"]) ∧
    (0 < fineHalf → 0 < ransomHalf → (fineHalf,ransomHalf) ≠ payment true n ∧ (fineHalf,ransomHalf) ≠ payment false n) := by
  refine ⟨by decide, ?_⟩
  simp [payment] <;> omega

end Talmud.TwoGrantsAndAlternatingDays
