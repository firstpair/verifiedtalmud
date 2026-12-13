import VerifiedTalmud.Catalog
/-! SOURCE Arakhin 32b:3–4. DISPUTE Compare Yoḥanan’s restricted similarity and Ashi’s proposal of namesakes. MODELING A property shared by cities need not determine legal status. -/
namespace Talmud.WalledNames
open Catalog

def eraWords : List String := ["יהושע", "בן", "נון"]

def analogy (p era : Person) (wall finalSale : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ era = «joshua» ∧ wall ∧ ¬finalSale
theorem obstruction (w f : Prop) (h : analogy «rabbi-yochanan-b-napacha» «joshua» w f) :
    ¬(w → f) := fun imp => h.2.2.2 (imp h.2.2.1)
def pair (p : Person) (a b : Nat) (name : Nat → String) (sale : Nat → Prop) :=
  p = «rav-ashi» ∧ name a = name b ∧ ¬sale a ∧ sale b
theorem different (a b : Nat) (name : Nat → String) (s : Nat → Prop) (h : pair «rav-ashi» a b name s) :
    a ≠ b ∧ ¬ Function.Injective name := by
  have n : a ≠ b := fun e => h.2.2.1 (e.symm ▸ h.2.2.2)
  exact ⟨n,fun i => n (i h.2.1)⟩
theorem possible : pair «rav-ashi» 0 1 (fun _ => "ירושלים") (fun i => i = 1) :=
  ⟨rfl,rfl,by decide,rfl⟩

end Talmud.WalledNames
