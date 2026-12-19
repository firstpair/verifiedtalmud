import VerifiedTalmud.Catalog
/-! 18a:1–2. The challenge concerns the source for the prohibitions. Compare a single collective heading with one heading for each expressly enumerated kind. The counts differ only with more than one kind. For the reading associated with Rabbi Shimon in Rava’s discussion count textual warnings rather than punishments per act. Adding a kind increases the separate count, while a nonempty collective count stays fixed. -/
namespace Talmud.ASeparateWarningForEachKind
open Catalog

def paragraph1 : List String := ["אלא", "קרא", "יתירא", "הוא", "מכדי", "כתיב", "(דברים", "יב,", "ו)", "והבאת", "שם", "ואכלת", "לפני", "ה'", "אלהיך", "במקום", "וגו", "לכתוב", "רחמנא", "לא", "תוכל", "לאוכלם", "מיהדר", "מפרש", "בהו", "רחמנא", "למה", "לי"]
def paragraph2 : List String := ["אלא", "ליחודי", "להו", "לאוי", "לכל", "חד", "וחד"]

def words : List String := paragraph1 ++ paragraph2
def context18ap3 : List String := ["גופא", "אמר", "רבא", "זר", "שאכל", "מן", "העולה", "לפני", "זריקה", "חוץ", "לחומה", "לרבי", "שמעון", "לוקה", "חמש", "ולילקי", "נמי", "משום", "(שמות", "כט,", "לג)", "וזר", "לא", "יאכל", "כי", "קדש", "הם", "הני", "מילי", "היכא", "דלכהנים", "חזי", "הכא", "דלכהנים", "נמי", "לא", "חזי"]
def context17bp12 : List String := ["והא", "אנן", "תנן", "אלו", "הן", "הלוקין"]
def grouped (n : Nat) := if n = 0 then 0 else 1
def separate (n : Nat) := n
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context18ap3.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context18ap3.drop 11).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (n : Nat) :
    ((words.drop 17).take 5 = ["לכתוב", "רחמנא", "לא", "תוכל", "לאוכלם"] ∧
     (words.drop 22).take 6 = ["מיהדר", "מפרש", "בהו", "רחמנא", "למה", "לי"]) ∧
    (((context17bp12.drop 0).take 6 = ["והא", "אנן", "תנן", "אלו", "הן", "הלוקין"]) ∧ (grouped n < separate n ↔ 1 < n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold grouped separate
  split <;> omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 6 = ["ליחודי", "להו", "לאוי", "לכל", "חד", "וחד"]) ∧
    (0 < n → separate (n+1) = separate n + 1 ∧ grouped (n+1) = grouped n) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [separate, grouped, Nat.ne_of_gt h]

end Talmud.ASeparateWarningForEachKind
