import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Sanhedrin 10:4:3–4. Separate the two answers about intercession. Do not deduce the final status of the group from either attribution. -/
namespace Talmud.KorahPrayer
open Catalog

def mosesVerse : List String := ["יְחִי", "רְאוּבֵן", "וְאַל", "יָמוֹת."]

def report (group authority intercessor : Person) :=
  group = «korach» ∧ (authority = «rabbi-shmuel-b-nahmani» ∧ intercessor = «moses» ∨ authority = «rabbi-yehoshua-b-levi» ∧ intercessor = «hannah»)
theorem decode (p q : Person) (h : report «korach» p q) :
    (q = «moses» ↔ p = «rabbi-shmuel-b-nahmani») ∧ (q = «hannah» ↔ p = «rabbi-yehoshua-b-levi») := by
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem functional (p a b : Person) (h : report «korach» p a) (k : report «korach» p b) : a = b := by
  have : «rabbi-shmuel-b-nahmani» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold report at *
  grind
theorem different : report «korach» «rabbi-shmuel-b-nahmani» «moses» ∧ report «korach» «rabbi-yehoshua-b-levi» «hannah» ∧
    ¬∃ a, report «korach» «rabbi-shmuel-b-nahmani» a ∧ report «korach» «rabbi-yehoshua-b-levi» a := by
  simp [report,show «rabbi-shmuel-b-nahmani» ≠ «rabbi-yehoshua-b-levi» by decide, show «rabbi-yehoshua-b-levi» ≠ «rabbi-shmuel-b-nahmani» by decide,show «moses» ≠ «hannah» by decide]
theorem reubenVerse : ¬∃ a, report «korach» a «reuben» := by
  simp [report,show «reuben» ≠ «moses» by decide,show «reuben» ≠ «hannah» by decide]

end Talmud.KorahPrayer
