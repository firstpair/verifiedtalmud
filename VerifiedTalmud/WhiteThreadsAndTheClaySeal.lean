import VerifiedTalmud.Catalog
/-! 43b:13–14. Blue to sea, sea to sky, sky to throne. The clay seal stands for the white threads, which are easy to obtain. The numbers only order the two penalties. -/
namespace Talmud.WhiteThreadsAndTheClaySeal
open Catalog

def paragraph13 : List String := ["תניא", "היה", "ר'", "מאיר", "אומר", "מה", "נשתנה", "תכלת", "מכל", "מיני", "צבעונין", "מפני", "שהתכלת", "דומה", "לים", "וים", "דומה", "לרקיע", "ורקיע", "לכסא", "הכבוד", "שנאמר", "(שמות", "כד,", "י)", "ותחת", "רגליו", "כמעשה", "לבנת", "הספיר", "וכעצם", "השמים", "לטהר", "וכתיב", "(יחזקאל", "א,", "כו)", "כמראה", "אבן", "ספיר", "דמות", "כסא"]
def paragraph14 : List String := ["תניא", "היה", "רבי", "מאיר", "אומר", "גדול", "עונשו", "של", "לבן", "יותר", "מעונשו", "של", "תכלת", "משל", "למה", "הדבר", "דומה", "למלך", "בשר", "ודם", "שאמר", "לשני", "עבדיו", "לאחד", "אמר", "הבא", "לי", "חותם", "של", "טיט", "ולאחד", "אמר", "הבא", "לי", "חותם", "של", "זהב", "ופשעו", "שניהם", "ולא", "הביאו", "איזה", "מהן", "עונשו", "מרובה", "הוי", "אומר", "זה", "שאמר", "לו", "הבא", "לי", "חותם", "של", "טיט", "ולא", "הביא"]

def words : List String := paragraph13 ++ paragraph14
abbrev penalty (claySeal failed : Bool) : Nat := if failed then (if claySeal then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 44).take 4 = ["רבי", "מאיר", "אומר", "גדול"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 9 = ["שהתכלת", "דומה", "לים", "וים", "דומה", "לרקיע", "ורקיע", "לכסא", "הכבוד"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 47).take 8 = ["גדול", "עונשו", "של", "לבן", "יותר", "מעונשו", "של", "תכלת"]) ∧
    (penalty false true < penalty true true ∧ penalty c false = 0) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhiteThreadsAndTheClaySeal
