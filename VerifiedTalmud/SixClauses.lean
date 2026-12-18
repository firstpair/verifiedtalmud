import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SixClauses
open Catalog
set_option autoImplicit false

def included (p : Person) (n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (6<n ∧ n≤15)

def attribution10 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "וכן", "תני", "ר'", "חייא", "בכולן", "אני", "קורא", "בהן", "האסורה", "לזה", "מותרת", "לזה", "ואחותה", "כשהיא", "יבמתה", "או", "חולצת", "או", "מתייבמת"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution10.drop 3).take 3 = ["אמר", "רב", "וכן"]) else
  if p = «rabbi-chiyya» then decide ((attribution10.drop 7).take 2 = ["ר'", "חייא"]) else
  false

theorem count (n : Nat) (x : included «rav-yehudah-b-yechezkel» n) : (participant «rav» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (1≤n-6 ∧ n-6≤9) := by
  refine ⟨by decide, ?_⟩
  unfold included at *
  grind

theorem inverse (k : Nat) : (participant «rav» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (included «rav-yehudah-b-yechezkel» (6+k) ↔ 1≤k ∧ k≤9) := by
  refine ⟨by decide, ?_⟩
  unfold included at *
  grind

end Talmud.SixClauses
