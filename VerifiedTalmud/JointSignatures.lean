import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:1:7,9.
MODEL: Conditions for joint messengers, proof of invalidity and
the physical delivery requirement are independent screens. Units held
indicate control, including control by an attached thread.
-/

namespace Talmud.JointSignatures
open Catalog

def clear (authority : Person) (written signed : Bool) :=
  authority = «rav» ∨ (authority = «rabbi-yochanan-b-napacha» ∧ written ∧ signed)

theorem disputed (w s : Bool) :
    (clear «rav» w s ∧ ¬ clear «rabbi-yochanan-b-napacha» w s) ↔
    w = false ∨ s = false := by
  cases w <;> cases s <;> unfold clear <;> decide

def enough (reporter teacher : Person) (written signed : Bool) : Prop :=
  reporter = «rebbi-yose-b-yose» ∧ clear teacher written signed

theorem independentClauses (w s : Bool)
    (h : enough «rebbi-yose-b-yose» «rabbi-yochanan-b-napacha» w s) :
    ¬ enough «rebbi-yose-b-yose» «rabbi-yochanan-b-napacha» (!w) s ∧
    ¬ enough «rebbi-yose-b-yose» «rabbi-yochanan-b-napacha» w (!s) := by
  cases w <;> cases s <;> revert h <;> unfold enough clear <;> decide

def joint (questioner reader : Person) (hers his heldByHim : Nat) : Prop :=
  questioner = «rabbi-ezra» ∧ reader = «rabbi-elazar-b-pedat» ∧
  0 < hers ∧ 0 < his ∧ his ≤ heldByHim

theorem blocked (a b c : Nat) (h : joint «rabbi-ezra» «rabbi-elazar-b-pedat» a b c) :
    0 < c ∧ ¬ c = 0 := by
  unfold joint at h
  omega

theorem converseFails (n : Nat) :
    ∃ c, 0 < c ∧ n + c > n ∧
      ¬ ∃ b, joint «rabbi-ezra» «rabbi-elazar-b-pedat» n b (c-1) := by
  exact ⟨1,by decide,by omega,fun ⟨_,h⟩ => by have := (blocked _ _ _ h).1; omega⟩

end Talmud.JointSignatures
