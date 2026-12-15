import VerifiedTalmud.Catalog
/-! 86b:2–3. Model Rav’s proposed division in equal units from the beginning of night, assigning the midpoint to the second interval. Use half-open intervals and test the proposal independently of later objections. -/
namespace Talmud.RavsDivisionOfTheNight
open Catalog

def paragraph2 : List String := ["אמר", "רב", "כתוב", "אחד", "אומר", "(ויקרא", "ו,", "ב)", "כל", "הלילה", "והקטיר", "וכתוב", "אחד", "אומר", "(ויקרא", "ו,", "ב)", "כל", "הלילה", "והרים"]
def paragraph3 : List String := ["חלקיהו", "חציו", "להקטרה", "וחציו", "להרמה"]

def words : List String := paragraph2 ++ paragraph3
abbrev burning (elapsed halfNight : Nat) : Prop := elapsed < halfNight
abbrev removal (elapsed halfNight : Nat) : Prop := halfNight ≤ elapsed ∧ elapsed < 2*halfNight

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (t h : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "כתוב", "אחד", "אומר"] ∧
     (words.drop 8).take 3 = ["כל", "הלילה", "והקטיר"] ∧
     (words.drop 17).take 3 = ["כל", "הלילה", "והרים"] ∧
     (words.drop 20).take 5 = ["חלקיהו", "חציו", "להקטרה", "וחציו", "להרמה"]) ∧
    ((burning t h ∨ removal t h) ↔ t < 2*h) := by
  refine ⟨by decide, ?_⟩
  unfold burning removal; omega

theorem consequence (t h : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["חלקיהו", "חציו", "להקטרה", "וחציו", "להרמה"]) ∧
    (burning t h ↔ removal (t+h) h) := by
  refine ⟨by decide, ?_⟩
  unfold burning removal; omega

end Talmud.RavsDivisionOfTheNight
