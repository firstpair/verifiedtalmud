import VerifiedTalmud.Catalog
/-! 35a:4–6. Leave open which teacher limits the wording to vineyards. The two scope tests concern a fourth-year planting, with the remaining conditions assumed. -/
namespace Talmud.UnassignedOrchard
open Catalog

def versions : List String := ["ר'", "חייא", "ור'", "שמעון", "ברבי", "חד", "תני", "כרם", "רבעי", "וחד", "תני", "נטע", "רבעי"]

def account (narrow broad : Person) :=
  (narrow = «rabbi-chiyya» ∧ broad = «rabbi-shimon-b-rabbi») ∨ (narrow = «rabbi-shimon-b-rabbi» ∧ broad = «rabbi-chiyya»)
def included (narrow speaker : Person) (vine : Prop) := narrow ≠ speaker ∨ vine

theorem underdetermined : account «rabbi-chiyya» «rabbi-shimon-b-rabbi» ∧ account «rabbi-shimon-b-rabbi» «rabbi-chiyya» ∧
    ¬ account «rabbi-chiyya» «rabbi-chiyya» := by
  unfold account
  decide

theorem consensus (n b : Person) (h : account n b) (v : Prop) :
    included n «rabbi-chiyya» v ∧ included n «rabbi-shimon-b-rabbi» v ↔ v := by
  have d : «rabbi-chiyya» ≠ «rabbi-shimon-b-rabbi» := by decide
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [included,d,Ne.symm d]

theorem discriminate (n b : Person) (h : account n b) :
    included n «rabbi-chiyya» False ↔ b = «rabbi-chiyya» := by
  have d : «rabbi-chiyya» ≠ «rabbi-shimon-b-rabbi» := by decide
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [included,Ne.symm d]

end Talmud.UnassignedOrchard
