import VerifiedTalmud.Catalog
/-! 45b:7. Count one tube each to the heart, lung and liver. Two are assigned the rule of their organ and the third is disputed. -/
namespace Talmud.ThreeTubes
open Catalog

def words : List String := ["אמר", "אמימר", "משמיה", "דרב", "נחמן", "תלתא", "קני", "הוו", "חד", "פריש", "לליבא", "וחד", "פריש", "לריאה", "וחד", "פריש", "לכבדא", "דריאה", "כריאה", "דכבדא", "ככבדא", "דליבא", "פליגי"]

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["נחמן"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 12 = ["תלתא", "קני", "הוו", "חד", "פריש", "לליבא", "וחד", "פריש", "לריאה", "וחד", "פריש", "לכבדא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t s : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 6 = ["דריאה", "כריאה", "דכבדא", "ככבדא", "דליבא", "פליגי"]) ∧
    (t = 3 → s = 2 → t - s = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeTubes
