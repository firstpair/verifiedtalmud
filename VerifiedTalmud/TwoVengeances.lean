import VerifiedTalmud.Catalog
/-! 33a:23. Assign each of the two mentions to exactly one purpose, with one for good. One mention for each purpose gives the two in the verse. -/
namespace Talmud.TwoVengeances
open Catalog

def words : List String := ["אמר", "ליה", "אין", "במילתה", "מיהא", "גדולה", "היא", "והיינו", "דאמר", "עולא", "שתי", "נקמות", "הללו", "למה", "אחת", "לטובה", "ואחת", "לרעה", "לטובה", "דכתיב", "(דברים", "לג,", "ב)", "הופיע", "מהר", "פארן", "לרעה", "דכתיב", "אל", "נקמות", "ה'", "אל", "נקמות", "הופיע:"]

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 9).take 1 = ["עולא"]) else
  false

theorem textualCase (g b : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 10).take 8 = ["שתי", "נקמות", "הללו", "למה", "אחת", "לטובה", "ואחת", "לרעה"]) ∧
    (g + b = 2 → g = 1 → b = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g b : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 18).take 2 = ["לטובה", "דכתיב"]) ∧
    (g = 1 → b = 1 → g + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoVengeances
