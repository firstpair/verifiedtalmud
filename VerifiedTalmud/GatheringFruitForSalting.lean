import VerifiedTalmud.Catalog
/-! 89b:10. Fix dipping in salt and count fruits taken together. Only this route to tithing is modeled. Use Rav Mattana’s reading of gathering as requiring at least two items. Count disjoint groups. -/
namespace Talmud.GatheringFruitForSalting
open Catalog

def words : List String := ["ותרתי", "דקבעא", "ספיתא", "מנא", "לן", "אמר", "רב", "מתנא", "דאמר", "קרא", "(מיכה", "ד,", "יב)", "כי", "קבצם", "כעמיר", "גורנה"]

abbrev gathered (n : Nat) := 2 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 6).take 2 = ["רב", "מתנא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 0).take 5 = ["ותרתי", "דקבעא", "ספיתא", "מנא", "לן"]) ∧
    ((¬ gathered n ∧ gathered (n+1)) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold gathered; omega

theorem consequence (a b : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 5).take 12 = ["אמר", "רב", "מתנא", "דאמר", "קרא", "(מיכה", "ד,", "יב)", "כי", "קבצם", "כעמיר", "גורנה"]) ∧
    (0 < a → 0 < b → gathered (a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold gathered; omega

end Talmud.GatheringFruitForSalting
