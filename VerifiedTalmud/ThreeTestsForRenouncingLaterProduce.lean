import VerifiedTalmud.Catalog
/-! 83b:7–9. Model the phrases about produce of produce and perpetuity separately in Rabbi Yehuda’s formula. Compare the ordered answers for produce alone and forever alone. This proves distinguishability without selecting the correct reading. -/
namespace Talmud.ThreeTestsForRenouncingLaterProduce
open Catalog

def paragraph7 : List String := ["איבעיא", "להו", "לרבי", "יהודה", "פירי", "פירות", "דוקא", "או", "דלמא", "עד", "עולם", "דוקא", "או", "דלמא", "תרוייהו", "דוקא"]
def paragraph8 : List String := ["אם", "תמצי", "לומר", "פירי", "פירות", "דוקא", "עד", "עולם", "למה", "לי", "הא", "קמ\"ל", "כיון", "דכתב", "לה", "פירי", "פירות", "כמאן", "דכתב", "לה", "עד", "עולם", "דמי"]
def paragraph9 : List String := ["ואם", "תמצי", "לומר", "עד", "עולם", "דוקא", "פירי", "פירות", "למה", "לי", "הא", "קמ\"ל", "אע\"ג", "דכתב", "לה", "פירי", "פירות", "אי", "כתב", "לה", "עד", "עולם", "אין", "אי", "לא", "לא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
inductive Test where | produce | forever | both deriving DecidableEq
abbrev works (p f : Bool) : Test → Bool | .produce => p | .forever => f | .both => p && f

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (t : Test) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 12 = ["פירי", "פירות", "דוקא", "או", "דלמא", "עד", "עולם", "דוקא", "או", "דלמא", "תרוייהו", "דוקא"]) ∧
    (works true true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> rfl

theorem consequence (x y : Test) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 6 = ["כמאן", "דכתב", "לה", "עד", "עולם", "דמי"] ∧
     (words.drop 56).take 9 = ["אי", "כתב", "לה", "עד", "עולם", "אין", "אי", "לא", "לא"]) ∧
    ((works true false x, works false true x) = (works true false y, works false true y) ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.ThreeTestsForRenouncingLaterProduce
