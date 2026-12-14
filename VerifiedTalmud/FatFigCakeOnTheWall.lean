import VerifiedTalmud.Catalog
/-! 100a:5–6. Above ten handbreadths it is as if thrown in the air, below ten as if thrown on the ground. The first flag marks a hit below ten handbreadths and the second an object that sticks, like a fat fig cake. Only then is he liable. -/
namespace Talmud.FatFigCakeOnTheWall
open Catalog

def paragraph5 : List String := ["מתני׳", "הזורק", "ארבע", "אמות", "בכותל", "למעלה", "מעשרה", "טפחים", "כזורק", "באויר", "למטה", "מעשרה", "טפחים", "כזורק", "בארץ", "הזורק", "בארץ", "ארבע", "אמות", "חייב:"]
def paragraph6 : List String := ["גמ׳", "והא", "לא", "נח", "א\"ר", "יוחנן", "בדבילה", "שמינה", "שנינו"]

def words : List String := paragraph5 ++ paragraph6
abbrev likeGround (handbreadths : Nat) : Bool := decide (handbreadths < 10)
abbrev liableThrowWall (belowTen sticks : Bool) := belowTen && sticks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["למעלה", "מעשרה", "טפחים", "כזורק", "באויר"]) ∧
    (likeGround 9 = true ∧ likeGround 10 = false ∧ likeGround 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 3 = ["בדבילה", "שמינה", "שנינו"]) ∧
    (liableThrowWall b s = true ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.FatFigCakeOnTheWall
