import VerifiedTalmud.Catalog
/-! 55b:5. For Rabbah bar Rav Huna, increasing a qualifying distance by one cubit first carries it outside his measure at the step from two thousand. His son Rava also allows a greater distance. From any qualifying gap, the first added length past the father’s bound is the unused allowance plus one. -/
namespace Talmud.RabbahBarHunaAndTheBow
open Catalog

def words : List String := ["וכמה", "הוי", "בין", "יתר", "לקשת", "רבה", "בר", "רב", "הונא", "אמר", "אלפים", "אמה", "רבא", "בריה", "דרבה", "בר", "רב", "הונא", "אמר", "אפילו", "יתר", "מאלפים", "אמה"]

def withinGap (n : Nat) := n ≤ 2000

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 5).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 5).take 7 = ["רבה", "בר", "רב", "הונא", "אמר", "אלפים", "אמה"]) ∧
    ((withinGap d ∧ ¬ withinGap (d+1)) ↔ d = 2000) := by
  refine ⟨by decide, ?_⟩
  unfold withinGap
  omega

theorem consequence (d n : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 12).take 11 = ["רבא", "בריה", "דרבה", "בר", "רב", "הונא", "אמר", "אפילו", "יתר", "מאלפים", "אמה"]) ∧
    (withinGap d → (¬ withinGap (d+n) ↔ 2000-d+1 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold withinGap
  omega

end Talmud.RabbahBarHunaAndTheBow
