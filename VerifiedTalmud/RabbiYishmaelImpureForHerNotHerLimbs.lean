import VerifiedTalmud.Catalog
/-! 3a:24. Rabbi Yishmael: the priest becomes impure for his wife; flags: the body is whole, it is his wife. He may not become impure to bury only her limbs. -/
namespace Talmud.RabbiYishmaelImpureForHerNotHerLimbs
open Catalog

def words : List String := ["ורבי", "ישמעאל", "לה", "מיטמא", "ואין", "מיטמא", "לאיבריה"]

abbrev mayDefile (whole wife : Bool) : Bool := wife && whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["ורבי", "ישמעאל", "לה", "מיטמא"]) ∧
    (mayDefile true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 3 = ["ואין", "מיטמא", "לאיבריה"]) ∧
    (mayDefile false true = false ∧ mayDefile true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYishmaelImpureForHerNotHerLimbs
