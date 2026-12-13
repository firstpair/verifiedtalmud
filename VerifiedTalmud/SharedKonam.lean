import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 1:2:2. Rabbi Taḥlifa of Caesarea links two uses of konam. Rabbi Yehoshua reads the ruling as prohibiting the assets when the tool exists.
MODEL: Treat the same-expression equivalence and the conditional property restriction as separate steps. No general account of dedication.
-/
namespace Talmud.SharedKonam
open Catalog

def test (v : Person) (owns tool assets : Prop) := (v=«rebbi-tahlifa-from-caesarea» ∧ (tool ↔ assets)) ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ (owns → assets))

theorem chain (o t a : Prop) (p : test «rebbi-tahlifa-from-caesarea» o t a) (q : test «rabbi-yehoshua-b-hananyah» o t a) :
    (o → t ∧ a) ∧ (¬t → ¬o) := by
  simp [test,«rebbi-tahlifa-from-caesarea»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem undecided (o : Prop) :
    (test «rebbi-tahlifa-from-caesarea» o False False ∧ test «rabbi-yehoshua-b-hananyah» o False False) ∧ (test «rebbi-tahlifa-from-caesarea» o True True ∧ test «rabbi-yehoshua-b-hananyah» o True True) ↔ ¬o := by
  simp [test,«rebbi-tahlifa-from-caesarea»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.SharedKonam
