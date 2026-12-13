import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 71b:15-16. Rav places the boundary at Tulbaknei and Shmuel at the bridge. The argument considers different orders of the landmarks.
MODEL: Use increasing northward coordinates and a hypothetical common acceptable limit. Do not identify the alternate speaker or select a historical map.
-/
namespace Talmud.BridgeOrdering
open Catalog

def test (v : Person) (fort bridge limit : Nat) := limit<(if v=«rav» then fort else bridge)

theorem witness (f b : Nat) :
    (∃ l, test «rav» f b l ∧ ¬test «shmuel-(amora)» f b l) ↔ b<f := by
  constructor
  · rintro ⟨l,h⟩; simp [test,«rav»,«shmuel-(amora)»] at h; omega
  · intro h; exact ⟨b,by simp [test,«rav»,«shmuel-(amora)»,h]⟩

theorem inference (f b : Nat) :
    (∀ l, test «rav» f b l → test «shmuel-(amora)» f b l) ↔ f≤b := by
  constructor
  · intro h; have k:=h b; simp [test,«rav»,«shmuel-(amora)»] at k; omega
  · intro h l k; simp [test,«rav»,«shmuel-(amora)»] at *; omega

end Talmud.BridgeOrdering
