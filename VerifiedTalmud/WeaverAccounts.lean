import VerifiedTalmud.Catalog
/-! 17:1:7. The question and its addressee stay fixed. Keep variant answers separate. -/
namespace Talmud.WeaverAccounts
open Catalog

def positive : List String := ["מְטַלְטְלִין."]
def negative : List String := ["אֵין", "מְטַלְטְלִין."]

def version (asker teacher : Person) (pazi : Prop) (answer : List String) :=
  asker = «rabbi-yochanan-b-napacha» ∧ teacher = «rebbi-jehudah-b-levi» ∧ ((pazi ∧ answer = negative) ∨ (¬ pazi ∧ answer = positive))

theorem identify (v : Prop) (a : List String) (h : version «rabbi-yochanan-b-napacha» «rebbi-jehudah-b-levi» v a) :
    a.length = 2 ↔ v := by
  rcases h.2.2 with ⟨hv,rfl⟩ | ⟨hv,rfl⟩ <;> simp [hv,negative,positive]

theorem incompatibility (a : List String) :
    ¬ (version «rabbi-yochanan-b-napacha» «rebbi-jehudah-b-levi» True a ∧ version «rabbi-yochanan-b-napacha» «rebbi-jehudah-b-levi» False a) := by
  have n : negative ≠ positive := by decide
  unfold version
  grind

theorem exactNegation : negative = "אֵין" :: positive := by decide

end Talmud.WeaverAccounts
