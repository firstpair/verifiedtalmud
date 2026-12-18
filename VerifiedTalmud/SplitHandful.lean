import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SplitHandful
open Catalog
set_option autoImplicit false

def split (p : Person) (a b n : Nat) := p=«rava» ∧ (a+b=n ∧ (n≤a ∨ n≤b))

def attribution6 : List String := ["ומי", "אמר", "רבא", "הכי", "והא", "אתמר", "קומץ", "שחלקו", "בשני", "כלים", "רב", "נחמן", "אמר", "אינו", "קדוש", "ורבא", "אמר", "קדוש", "ואם", "איתא", "לילף", "מדם", "הדר", "ביה", "רבא", "מההיא"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution6.drop 10).take 4 = ["רב", "נחמן", "אמר", "אינו"]) else
  false

theorem failure (a b n : Nat) (x : a+b=n) : (participant «rav-nachman-b-yaakov» = true) ∧
    (¬ split «rava» a b n ↔ 0<a ∧ 0<b) := by
  refine ⟨by decide, ?_⟩
  unfold split at *
  grind

theorem restore (a b n k : Nat) (x : a+b=n) (h : k≤b) (s : 0<a) : (participant «rav-nachman-b-yaakov» = true) ∧
    (split «rava» (a+k) (b-k) n ↔ k=b) := by
  refine ⟨by decide, ?_⟩
  unfold split at *
  grind

end Talmud.SplitHandful
