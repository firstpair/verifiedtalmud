import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 111b:6. Ahadvoy, brother of Mar Aha, asks how to understand Meir. The dilemma stands.
MODEL: Compare two candidate explanations of exemption, not positive permission to tie.
-/
namespace Talmud.BowDilemma
open Catalog

def explanation (asker : Person) (byHand : Bool) (oneHand tight : Prop) :=
  asker = «rav-ahadvoi-brother-of-mar-aha» ∧
  (if byHand then oneHand else ¬ tight)

theorem competing (h t : Prop) :
    (explanation «rav-ahadvoi-brother-of-mar-aha» true h t ∧
    ¬ explanation «rav-ahadvoi-brother-of-mar-aha» false h t) ↔ h ∧ t := by
  simp [explanation]

theorem observational (h t : Prop) (k : h ↔ ¬ t) :
    ∀ a b, explanation «rav-ahadvoi-brother-of-mar-aha» a h t ↔
    explanation «rav-ahadvoi-brother-of-mar-aha» b h t := by
  intro a b
  cases a <;> cases b <;> simp [explanation, k]

theorem unresolved (h t : Prop) (hh : h) (ht : t) :
    (∃ b, explanation «rav-ahadvoi-brother-of-mar-aha» b h t) ∧
    (∃ b, ¬ explanation «rav-ahadvoi-brother-of-mar-aha» b h t) := by
  exact ⟨⟨true,by simp [explanation,hh]⟩,⟨false,by simp [explanation,ht]⟩⟩

end Talmud.BowDilemma
