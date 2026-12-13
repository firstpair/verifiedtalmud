import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 124b:6. Rava distinguishes Rav Mari bar Rachel's own position.
MODEL: the stricter test asks whether a household or guest need remains.
Use interchangeable cushions and add the two needs without overlap.
-/
namespace Talmud.CushionReserve
open Catalog

def needed (asker : Person) (home guests spare : Nat) :=
  asker = «rav-mari-b-rachel» ∧ spare < home + guests

theorem guestReply (h g s : Nat) (stock : h ≤ s) :
    needed «rav-mari-b-rachel» h g s ↔ s-h < g := by
  simp [needed]
  omega

theorem threshold (h g s : Nat) :
    (needed «rav-mari-b-rachel» h g s ∧ ¬needed «rav-mari-b-rachel» h g (s+1)) ↔
       s+1 = h+g := by
  simp [needed]
  omega

theorem homeInsufficient (h s : Nat) (stock : h ≤ s) :
    ∃ a b, needed «rav-mari-b-rachel» h a s ∧ ¬needed «rav-mari-b-rachel» h b s := by
  exact ⟨s+1,0,by simp [needed]; omega⟩

end Talmud.CushionReserve
