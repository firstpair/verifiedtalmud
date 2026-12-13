import VerifiedTalmud.Catalog
/-! 38a:10–15. ARGUMENT The four examples are checked separately from Rabbi Yohanan’s generalization. -/
namespace Talmud.PropheticExamples
open Catalog

def namesText : List String := ["אמר", "ר'", "יוחנן", "כל", "הנביאים", "עשירים", "היו", "מנלן", "ממשה", "ומשמואל", "מעמוס", "ומיונה"]

def cited (speaker : Person) := if speaker = «rabbi-yochanan-b-napacha» then [«moses»,«samuel-(prophet)»,«amos»,«jonah»] else []

theorem distinct : (cited «rabbi-yochanan-b-napacha»).Nodup ∧ (cited «rabbi-yochanan-b-napacha»).length = (namesText.drop 8).length := by
  decide

theorem witnesses (p : Person) :
    p ∈ cited «rabbi-yochanan-b-napacha» ↔ p = «moses» ∨ p = «samuel-(prophet)» ∨ p = «amos» ∨ p = «jonah» := by
  simp [cited]

theorem limit (p : Person) (h : p ∉ cited «rabbi-yochanan-b-napacha») :
    ∃ predicate : Person → Prop, (∀ q ∈ cited «rabbi-yochanan-b-napacha», predicate q) ∧ ¬predicate p :=
  ⟨fun q => q ∈ cited «rabbi-yochanan-b-napacha»,fun _ hx => hx,h⟩

theorem ship (paid fare : Nat) (a : «jonah» ∈ cited «rabbi-yochanan-b-napacha» → paid = fare)
    (b : fare = 4000) : paid = 4000 :=
  (a ((witnesses _).2 (.inr (.inr (.inr rfl))))).trans b

end Talmud.PropheticExamples
