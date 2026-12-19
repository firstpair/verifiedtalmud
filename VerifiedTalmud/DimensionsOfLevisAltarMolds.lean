import VerifiedTalmud.Catalog
/-! 54a:6–11. Levi gives square frame widths 32, 30, 28 and successive heights 1, 5, 3. The ramp reply measures opposite the place for the base. The widths do not by themselves prove a continuous foundation. The objection continues on 54b:1. The one-cubit horn molds provide the comparison in the next reply. Among the two proposed techniques only a removable insert leaves the stones whole. -/
namespace Talmud.DimensionsOfLevisAltarMolds
open Catalog

def paragraph6 : List String := ["תא", "שמע", "המזבח", "היה", "שלשים", "ושתים", "על", "שלשים", "ושתים", "הכא", "במאי", "עסקינן", "מן", "הצד"]
def paragraph7 : List String := ["ת\"ש", "נמצא", "פורח", "אמה", "על", "יסוד", "ואמה", "על", "סובב", "אימא", "כנגד", "אמה", "יסוד", "ועל", "אמה", "סובב:"]
def paragraph8 : List String := ["תא", "שמע", "דתני", "לוי", "כיצד", "בונין", "את", "המזבח", "מביאין", "מלבן", "שהוא", "שלשים", "ושתים", "על", "שלשים", "ושתים", "וגובהו", "אמה", "ומביא", "חלוקי", "אבנים", "מפולמות", "בין", "גדולות", "בין", "קטנות", "ומביא", "סיד", "וקוניא", "וזפת", "וממחה", "ושופך", "וזה", "הוא", "מקום", "יסוד"]
def paragraph9 : List String := ["וחוזר", "ומביא", "מלבן", "שהוא", "שלשים", "אמה", "על", "שלשים", "אמה", "וגובהו", "חמש", "אמות", "ומביא", "חלוקי", "אבנים", "כו'", "וחוזר", "ומביא", "מלבן", "שהוא", "כ\"ח", "על", "כ\"ח", "אמות", "וגובהו", "ג'", "אמות", "ומביא", "חלוקי", "כו'", "והוא", "מקום", "המערכה"]
def paragraph10 : List String := ["וחוזר", "ומביא", "מלבן", "שהוא", "אמה", "על", "אמה", "ומביא", "חלוקי", "אבנים", "מפולמות", "בין", "גדולות", "בין", "קטנות", "ומביא", "זפת", "וקוניא", "וממחה", "ושופך", "וזהו", "קרן", "וכן", "לכל", "קרן", "וקרן"]
def paragraph11 : List String := ["וכי", "תימא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context54bp1 : List String := ["דגייז", "ליה", "אבנים", "שלמות", "כתיב"]
def context54bp2 : List String := ["דמחית", "מידי", "מתותיה", "ושקיל", "ליה", "דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רב", "כהנא", "אבנים", "של", "קרנות", "חלולות", "היו", "דכתיב", "(זכריה", "ט,", "טו)", "ומלאו", "כמזרק", "כזויות", "מזבח", "הכא", "נמי", "אבנים", "שלמות", "אמר", "רחמנא", "אלא", "דמחית", "מידי", "מתותיה", "ושקיל", "ליה", "ה\"נ", "דמחית", "מידי", "מתותיה", "ושקיל", "ליה"]
def inset (side : Nat) := side - 2
def wholeStones (trimAfterPour : Bool) := !trimAfterPour
def gap (inserted cut : Bool) := inserted || cut

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 32).take 2 = ["דתני", "לוי"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 4).take 5 = ["שלשים", "ושתים", "על", "שלשים", "ושתים"] ∧
     (words.drop 12).take 2 = ["מן", "הצד"] ∧
     (words.drop 24).take 6 = ["כנגד", "אמה", "יסוד", "ועל", "אמה", "סובב:"] ∧
     (words.drop 32).take 2 = ["דתני", "לוי"] ∧
     (words.drop 46).take 2 = ["וגובהו", "אמה"] ∧
     (words.drop 75).take 3 = ["וגובהו", "חמש", "אמות"] ∧
     (words.drop 86).take 7 = ["כ\"ח", "על", "כ\"ח", "אמות", "וגובהו", "ג'", "אמות"]) ∧
    (inset 32 = 30 ∧ inset (inset 32) = 28 ∧ 1 + 5 + 3 = 9 ∧ (4 ≤ w → inset (inset w) + 4 = w)) := by
  refine ⟨by decide, ?_⟩
  unfold inset
  omega

theorem consequence (insert usedCut : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 101).take 5 = ["מלבן", "שהוא", "אמה", "על", "אמה"] ∧
     (words.drop 119).take 6 = ["וזהו", "קרן", "וכן", "לכל", "קרן", "וקרן"] ∧
     (words.drop 125).take 2 = ["וכי", "תימא"]) ∧
    (((context54bp1.drop 0).take 5 = ["דגייז", "ליה", "אבנים", "שלמות", "כתיב"] ∧ (context54bp2.drop 0).take 5 = ["דמחית", "מידי", "מתותיה", "ושקיל", "ליה"]) ∧ ((gap insert usedCut = true ∧ wholeStones usedCut = true) ↔ insert = true ∧ usedCut = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases insert <;> cases usedCut <;> decide

end Talmud.DimensionsOfLevisAltarMolds
