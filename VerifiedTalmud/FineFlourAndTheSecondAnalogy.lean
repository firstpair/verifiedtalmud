import VerifiedTalmud.Catalog
/-! 50a:12–14. Start with the explicit fine flour requirement for cooked bread. Count one analogy to loaves and another from loaves to wafers. An explicit oven-offering source could reach wafers in one step even with chaining disallowed. -/
namespace Talmud.FineFlourAndTheSecondAnalogy
open Catalog

def paragraph12 : List String := ["דבר", "הלמד", "בג\"ש", "מהו", "שילמד", "בג\"ש", "אמר", "רמי", "בר", "חמא", "תניא", "(ויקרא", "ז,", "יב)", "סלת", "מרבכת", "למדנו", "לרבוכה", "שבאה", "סולת"]
def paragraph13 : List String := ["חלות", "מניין", "ת\"ל", "חלות", "חלות", "רקיקין", "מניין", "ת\"ל", "מצות", "מצות"]
def paragraph14 : List String := ["אמר", "ליה", "רבינא", "ממאי", "דמצות", "מצות", "מחלות", "גמר", "דלמא", "ממאפה", "תנור", "גמר"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev depth (viaLoaves : Bool) : Nat := if viaLoaves then 2 else 1
abbrev flour (viaLoaves allowChain : Bool) := !viaLoaves || allowChain

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 7).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 6 = ["דבר", "הלמד", "בג\"ש", "מהו", "שילמד", "בג\"ש"] ∧
     (words.drop 20).take 10 = ["חלות", "מניין", "ת\"ל", "חלות", "חלות", "רקיקין", "מניין", "ת\"ל", "מצות", "מצות"]) ∧
    (depth true = 2 ∧ flour true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 33).take 9 = ["ממאי", "דמצות", "מצות", "מחלות", "גמר", "דלמא", "ממאפה", "תנור", "גמר"]) ∧
    (depth false < depth true ∧ flour false false = true ∧ flour true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineFlourAndTheSecondAnalogy
