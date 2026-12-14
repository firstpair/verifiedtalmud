import VerifiedTalmud.Catalog
/-! 28a:23–24. Take the roundabout path to exceed the direct one by some positive extra length, in one unit. Measure each user’s distance to the side path. Near for one and far for the other means the distances differ. -/
namespace Talmud.RoundaboutPathAnswers
open Catalog

def paragraph23 : List String := ["רב", "משרשיא", "אמר", "בנותן", "להם", "דרך", "עקלתון"]
def paragraph24 : List String := ["רב", "אשי", "אמר", "כל", "מן", "הצד", "דרך", "עקלתון", "הוא", "קרובה", "לזה", "ורחוקה", "לזה"]

def words : List String := paragraph23 ++ paragraph24


def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 1).take 1 = ["משרשיא"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 1 = ["אשי"]) else
  false

theorem textualCase (direct extra detour : Nat) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["בנותן", "להם", "דרך", "עקלתון"]) ∧
    (direct + extra = detour → 0 < extra → direct < detour) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 4 = ["קרובה", "לזה", "ורחוקה", "לזה"]) ∧
    (a < b → a ≠ b ∧ ¬ b < a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RoundaboutPathAnswers
