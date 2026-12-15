import VerifiedTalmud.Catalog
/-! 17a:23–24. Why sky-blue is singled out from all colors for the fringes; the chain of likeness he gives has four links. Sky-blue resembles the sea, the sea the sky, and the sky the Throne of Glory; each step is a likeness between neighbours, and the colour itself is not compared directly with the Throne. -/
namespace Talmud.SkyBlueLikeTheThrone
open Catalog

def paragraph23 : List String := ["אלא", "חוט", "של", "תכלת", "מאי", "היא", "דתניא", "היה", "ר\"מ", "אומר", "מה", "נשתנה", "תכלת", "מכל", "מיני", "צבעונין"]
def paragraph24 : List String := ["מפני", "שהתכלת", "דומה", "לים", "וים", "דומה", "לרקיע", "ורקיע", "דומה", "לכסא", "הכבוד", "שנאמר", "(שמות", "כד,", "י)", "ויראו", "את", "אלהי", "ישראל", "ותחת", "רגליו", "כמעשה", "לבנת", "הספיר", "וכעצם", "השמים", "לטהר", "וכתיב", "(יחזקאל", "א,", "כו)", "כמראה", "אבן", "ספיר", "דמות", "כסא"]

def words : List String := paragraph23 ++ paragraph24
abbrev chain : List String := ["sky-blue", "sea", "sky", "Throne of Glory"]
abbrev resembles (a b : String) : Bool := (chain.zip chain.tail).contains (a, b)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 3 = ["היה", "ר\"מ", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 6 = ["מה", "נשתנה", "תכלת", "מכל", "מיני", "צבעונין"]) ∧
    (chain.length = 4 ∧ chain.head? = some "sky-blue") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 7 = ["וים", "דומה", "לרקיע", "ורקיע", "דומה", "לכסא", "הכבוד"]) ∧
    (resembles "sea" "sky" = true ∧ resembles "sky" "Throne of Glory" = true ∧ resembles "sky-blue" "Throne of Glory" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkyBlueLikeTheThrone
