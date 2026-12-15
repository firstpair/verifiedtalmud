import VerifiedTalmud.Catalog
/-! 75b:6–7. The first flag marks protection sought before impurity, the second immersion in a ritual bath. ר"א is read as Rabbi Eliezer, as in the mishna this baraita discusses. A ritual bath raises the impure from impurity but does not keep the pure from becoming impure. On Rabbi Eliezer’s view, vows the husband nullified in advance do not take effect at all. -/
namespace Talmud.MikvehDoesNotGuardInAdvance
open Catalog

def paragraph6 : List String := ["ת\"ש", "אמרו", "לו", "לר\"א", "ומה", "מקוה", "שמעלה", "את", "הטמאין", "מטומאתן", "אין", "מציל", "על", "הטהורים", "מליטמא", "אדם", "שאין", "מעלה", "את", "הטמאין", "מטומאתן", "אינו", "דין", "הוא", "שלא", "יציל", "על", "הטהורין", "מליטמא"]
def paragraph7 : List String := ["שמע", "מינה", "לא", "חיילין"]

def words : List String := paragraph6 ++ paragraph7
abbrev mikvehSaves (beforeImpurity immersed : Bool) : Bool := !beforeImpurity && immersed
abbrev vowTakesEffect (nullifiedInAdvance followsEliezer : Bool) : Bool := !(nullifiedInAdvance && followsEliezer)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["אמרו", "לו", "לר\"א"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 5 = ["אין", "מציל", "על", "הטהורים", "מליטמא"]) ∧
    (mikvehSaves true m = false ∧ mikvehSaves false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 29).take 4 = ["שמע", "מינה", "לא", "חיילין"]) ∧
    (vowTakesEffect true true = false ∧ vowTakesEffect false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MikvehDoesNotGuardInAdvance
