import VerifiedTalmud.Catalog
/-! 84a:7–8. The school of Hiyya reads the transferable item as money in view of the existing general clause. The answer treats foot for foot as parallel wording. Separate that role from the monetary inference. -/
namespace Talmud.TheSchoolOfHiyyaAndTheSurplusPhrase
open Catalog

def paragraph7 : List String := ["דבי", "רבי", "חייא", "תנא", "אמר", "קרא", "(דברים", "יט,", "כא)", "יד", "ביד", "דבר", "הניתן", "מיד", "ליד", "ומאי", "ניהו", "ממון", "אלא", "מעתה", "(דברים", "יט,", "כא)", "רגל", "ברגל", "נמי", "הכי", "הוא"]
def paragraph8 : List String := ["אמרי", "דבי", "רבי", "חייא", "קרא", "יתירא", "קא", "דרשי", "מכדי", "כתיב", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו", "אי", "סלקא", "דעתך", "ממש", "יד", "ביד", "למה", "לי", "ש\"מ", "ממון", "רגל", "ברגל", "למה", "לי", "איידי", "דכתיב", "יד", "ביד", "כתב", "נמי", "רגל", "ברגל"]

def words : List String := paragraph7 ++ paragraph8
inductive Role where | monetary | parallel deriving DecidableEq
abbrev role (hand : Bool) := if hand then Role.monetary else Role.parallel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 9 = ["יד", "ביד", "דבר", "הניתן", "מיד", "ליד", "ומאי", "ניהו", "ממון"]) ∧
    (role true = .monetary) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 57).take 12 = ["רגל", "ברגל", "למה", "לי", "איידי", "דכתיב", "יד", "ביד", "כתב", "נמי", "רגל", "ברגל"]) ∧
    (role h = .parallel ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheSchoolOfHiyyaAndTheSurplusPhrase
