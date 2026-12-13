import VerifiedTalmud.Catalog
/-! 44b:8. Compare the two formulations of the saying, limiting the comparison to the condition of equal bulk. An exception withdraws a claim without asserting its opposite. Compare six and four as counts only, without assuming the reported preferences are equalities. The smallest positive count divisible into whole groups of both sizes is twelve. -/
namespace Talmud.YanaiAndTheExceptionForMeat
open Catalog

def words : List String := ["א\"ר", "ינאי", "א\"ר", "כל", "שהוא", "כביצה", "ביצה", "טובה", "ממנו", "כי", "אתא", "רבין", "אמר", "טבא", "ביעתא", "מגולגלתא", "משיתא", "קייסי", "סולתא", "כי", "אתא", "רב", "דימי", "אמר", "טבא", "ביעתא", "מגולגלתא", "משיתא", "מטויתא", "מארבע", "מבושלתא", "כל", "שהוא", "כביצה", "ביצה", "טובה", "הימנו", "לבר", "מבשרא:"]

def claimed (meat sameBulk : Bool) := sameBulk && !meat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 1 = ["ינאי"]) else
  if p = «rav-dimi» then decide ((words.drop 21).take 2 = ["רב", "דימי"]) else
  if p = «ravin» then decide ((words.drop 11).take 1 = ["רבין"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 3).take 6 = ["כל", "שהוא", "כביצה", "ביצה", "טובה", "ממנו"] ∧
     (words.drop 31).take 6 = ["כל", "שהוא", "כביצה", "ביצה", "טובה", "הימנו"] ∧
     (words.drop 37).take 2 = ["לבר", "מבשרא:"]) ∧
    (claimed m s ≠ s ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 27).take 2 = ["משיתא", "מטויתא"] ∧
     (words.drop 29).take 2 = ["מארבע", "מבושלתא"]) ∧
    (0 < a → 6*a = 4*b → 12 ≤ 6*a ∧ (6*a = 12 ↔ a = 2 ∧ b = 3)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YanaiAndTheExceptionForMeat
