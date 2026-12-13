import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 7:2:1. Three layered vines with visible stems. Four to eight cubits. Meir’s cotton case separately distinguishes prohibition from sanctification.
MODEL: Two consecutive integer gaps in a row with inclusive bounds. Do not identify the two possible Eleazar bar Zadok keys.
-/
namespace Talmud.ThreeVisibleVines
open Catalog

def grouped (a b : Nat) := 4≤a ∧ a≤8 ∧ 4≤b ∧ b≤8

theorem span (n : Nat) :
    (∃ a b, grouped a b ∧ a+b=n) ↔ 8≤n ∧ n≤16 := by
  constructor
  · rintro ⟨a,b,⟨_,_,_,_⟩,h⟩; omega
  · intro h; exact ⟨n/2,n-n/2,by unfold grouped; omega,by omega⟩

theorem position (a b : Nat) :
    grouped a b ↔ max 4 (a+b-8)≤a ∧ a≤min 8 (a+b-4) ∧ 8≤a+b := by
  unfold grouped; omega

def cotton (v : Person) (ban sanctifies : Prop) :=
  v=«rabbi-meir» ∧ ban ∧ ¬sanctifies

theorem distinction (p s : Prop) (h : cotton «rabbi-meir» p s) :
    ¬(p → s) ∧ (s → p) := by
  exact ⟨fun f => h.2.2 (f h.2.1),fun _ => h.2.1⟩

end Talmud.ThreeVisibleVines
