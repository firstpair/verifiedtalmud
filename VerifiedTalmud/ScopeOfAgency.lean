import VerifiedTalmud.Catalog
/-! 23b:3. Test the proposal that the priests act as agents of ordinary people. -/
namespace Talmud.ScopeOfAgency
open Catalog

def words : List String := ["ואלא", "הא", "דאמר", "רב", "הונא", "בריה", "דרב", "יהושע", "הני", "כהני", "שלוחי", "דרחמנא", "נינהו", "דאי", "סלקא", "דעתך", "שלוחי", "דידן", "נינהו", "מי", "איכא", "מידי", "דאנן", "לא", "מצינן", "עבדינן", "ואינהו", "מצי", "עבדי"]

def delegated (p : Person) {α : Type} (owner agent : α → Prop) :=
  p = «rav-huna-b-r-yehoshua» ∧ ∀ x, agent x → owner x
theorem obstruction {α : Type} (o a : α → Prop) (x : α) (ha : a x) (ho : ¬ o x) :
    ¬ delegated «rav-huna-b-r-yehoshua» o a := fun h => ho (h.2 x ha)
theorem test {α : Type} (o a : α → Prop) :
    ¬ delegated «rav-huna-b-r-yehoshua» o a ↔ ∃ x, a x ∧ ¬ o x := by
  simp [delegated]
theorem source : words[10]? = words[16]? ∧ words[11]? = some "דרחמנא" ∧
    words[17]? = some "דידן" ∧ ¬ delegated «rav-huna-b-r-yehoshua» (fun _ : Unit => False) (fun _ => True) := by
  exact ⟨by decide,by decide,by decide,obstruction _ _ () trivial id⟩

end Talmud.ScopeOfAgency
