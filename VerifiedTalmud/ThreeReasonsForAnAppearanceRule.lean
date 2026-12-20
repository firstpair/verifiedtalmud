import VerifiedTalmud.Catalog
/-! 12a:11, 12a:12. One can move farther with the thorn but the coins stay put. In Rav Yehuda’s report from Rav, for the prohibited appearance the relevant feature is semblance of bowing, independently of observers. Code pain, monetary loss and the danger raised in the text as three distinct circumstances. The argument concerns the need to teach each example. -/
namespace Talmud.ThreeReasonsForAnAppearanceRule
open Catalog

def paragraph11 : List String := ["וצריכא", "דאי", "תנא", "קוץ", "משום", "דאפשר", "למיזל", "קמיה", "ומשקליה", "אבל", "מעות", "דלא", "אפשר", "אימא", "לא"]
def paragraph12 : List String := ["ואי", "תנא", "מעות", "דממונא", "אבל", "קוץ", "דצערא", "אימא", "לא", "ואי", "תנא", "הני", "תרתי", "משום", "דליכא", "סכנה", "אבל", "מעיין", "דאיכא", "סכנה", "דאי", "לא", "שתי", "מיית", "אימא", "לא", "צריכא"]
def context12ap10 : List String := ["מאי", "אינו", "נראה", "אילימא", "דלא", "מתחזי", "והאמר", "רב", "יהודה", "אמר", "רב", "כל", "מקום", "שאסרו", "חכמים", "מפני", "מראית", "העין", "אפילו", "בחדרי", "חדרים", "אסור", "אלא", "אימא", "אם", "אינו", "נראה", "כמשתחוה", "לעבודת", "כוכבים", "מותר"]
def context12ap8 : List String := ["ישב", "לו", "קוץ", "בפני", "עבודת", "כוכבים", "לא", "ישחה", "ויטלנה", "מפני", "שנראה", "כמשתחוה", "לעבודת", "כוכבים", "ואם", "אינו", "נראה", "מותר", "נתפזרו", "לו", "מעותיו", "בפני", "עבודת", "כוכבים", "לא", "ישחה", "ויטלם", "מפני", "שנראה", "כמשתחוה", "לעבודת", "כוכבים", "ואם", "אינו", "נראה", "מותר"]
def context12ap9 : List String := ["מעיין", "המושך", "לפני", "עבודת", "כוכבים", "לא", "ישחה", "וישתה", "מפני", "שנראה", "כמשתחוה", "לעבודת", "כוכבים", "ואם", "אינו", "נראה", "מותר", "פרצופות", "המקלחין", "מים", "לכרכין", "לא", "יניח", "פיו", "על", "פיהם", "וישתה", "מפני", "שנראה", "כמנשק", "לעבודת", "כוכבים", "כיוצא", "בו", "לא", "יניח", "פיו", "על", "סילון", "וישתה", "מפני", "הסכנה"]
def words : List String := paragraph11 ++ paragraph12

inductive Case where | thorn | coins | spring
  deriving DecidableEq
def reason : Case → Nat
  | .thorn => 0
  | .coins => 1
  | .spring => 2
def appears (resembles _seen : Bool) := resembles

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context12ap10.drop 7).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((context12ap10.drop 9).take 2 = ["אמר", "רב"]) else
  false

theorem movable (seen : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context12ap8.drop 9).take 3 = ["מפני", "שנראה", "כמשתחוה"] ∧
     (words.drop 1).take 8 = ["דאי", "תנא", "קוץ", "משום", "דאפשר", "למיזל", "קמיה", "ומשקליה"] ∧
     (words.drop 9).take 4 = ["אבל", "מעות", "דלא", "אפשר"]) ∧
    (reason .thorn ≠ reason .coins ∧ appears true seen = true) := by
  refine ⟨by decide, ?_⟩
  cases seen <;> decide

theorem distinct (x y : Case) :
    ((context12ap9.drop 0).take 5 = ["מעיין", "המושך", "לפני", "עבודת", "כוכבים"] ∧
     (words.drop 17).take 5 = ["מעות", "דממונא", "אבל", "קוץ", "דצערא"] ∧
     (words.drop 28).take 7 = ["משום", "דליכא", "סכנה", "אבל", "מעיין", "דאיכא", "סכנה"]) ∧
    (reason x = reason y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.ThreeReasonsForAnAppearanceRule
