import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RopeBudget
open Catalog
set_option autoImplicit false

def partition (p : Person) (a b c d u : Nat) := p=«abaye» ∧ (0<u ∧ a<3*u ∧ b<3*u ∧ c<4*u ∧ a+b+c+d=10*u)

def attribution13 : List String := ["גמ׳", "אמר", "רב", "המנונא", "אמר", "רב", "הרי", "אמרו", "עומד", "מרובה", "על", "הפרוץ", "בשתי", "הוי", "עומד", "בעי", "רב", "המנונא", "בערב", "מאי"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution13.drop 1).take 3 = ["אמר", "רב", "המנונא"]) else
  if p = «rav» then decide ((attribution13.drop 4).take 3 = ["אמר", "רב", "הרי"]) else
  false

theorem necessity (a b c d u : Nat) (x : partition «abaye» a b c d u) (y : c<3*u) : (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rav» = true) ∧
    (u<d ∧ d≥u+3) := by
  refine ⟨by decide, ?_⟩
  unfold partition at *
  grind

theorem counter (u : Nat) (x : 3≤u) : (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rav» = true) ∧
    (partition «abaye» (3*u-1) (3*u-1) (4*u-1) 3 u ∧ 3≤u ∧ 4*u-1<6*u) := by
  refine ⟨by decide, ?_⟩
  unfold partition at *
  grind

end Talmud.RopeBudget
