import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra  9:5:4. Perira presents radishes reportedly sown after the Sabbatical
year. Test exclusion by timing alone.
MODEL: elapsed whole time units since the boundary. A positive harvest
interval may have a hypothetical lower bound. No agronomic claim.
-/
namespace Talmud.RadishWindow
open Catalog

def account (donor : Person) (start elapsed presented fast : Nat) :=
  donor = «rebbi-perira» ∧ 0 < elapsed ∧ start + elapsed ≤ presented ∧ presented < fast

theorem possible (minimum presented fast : Nat) :
    (∃ start duration, account «rebbi-perira» start duration presented fast ∧ minimum ≤ duration) ↔
      max 1 minimum ≤ presented ∧ presented < fast := by
  unfold account
  constructor
  · rintro ⟨_,_,⟨_,_,_,_⟩,_⟩
    omega
  · exact fun h => ⟨0,max 1 minimum,⟨rfl,by omega,by omega,by omega⟩,by omega⟩

theorem defeatsEmbargo (s d p f wait : Nat)
    (h : account «rebbi-perira» s d p f)
    (claim : ∀ a b day, account «rebbi-perira» a b day f → wait ≤ day) :
    wait ≤ 1 := by
  have hf := h.2
  exact claim 0 1 1 ⟨rfl,by omega,by omega,by omega⟩

theorem daysUnderdetermined (p f : Nat) (observed : 0 < p) (early : p < f) :
    (∃ a b x y, account «rebbi-perira» a x p f ∧
      account «rebbi-perira» b y p f ∧ a ≠ b) ↔ 2 ≤ p := by
  unfold account
  constructor
  · rintro ⟨_,_,_,_,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_⟩
    omega
  · exact fun h => ⟨0,1,1,1,by simp; omega⟩

end Talmud.RadishWindow
