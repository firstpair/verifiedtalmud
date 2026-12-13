import VerifiedTalmud.Catalog
/-! Nazir 4a:10–12. Test the ambiguity explained by the Gemara
with two hypothetical namesakes. Repeated names in these descriptions
are labels. Neither hypothetical person is added to the historical index. -/
namespace Talmud.SamsonDescriptors
open Catalog

inductive Candidate where | hero | sameName | sameFatherName deriving DecidableEq
open Candidate

def named (p : Person) (_ : Candidate) := p = «samson»
def fatherLabel (p : Person) (c : Candidate) := p = «manoah» ∧ c ≠ sameName
def husbandLabel (p : Person) (c : Candidate) := p = «delilah» ∧ c = hero
theorem first : ∃ c, named «samson» c ∧ ¬fatherLabel «manoah» c :=
  ⟨sameName,rfl,fun h => h.2 rfl⟩
theorem second : ∃ c, named «samson» c ∧ fatherLabel «manoah» c ∧ ¬husbandLabel «delilah» c :=
  ⟨sameFatherName,rfl,⟨rfl,by decide⟩,fun h => by cases h.2⟩
theorem unique (c : Candidate) :
    named «samson» c ∧ fatherLabel «manoah» c ∧ husbandLabel «delilah» c ↔ c = hero := by
  cases c <;> simp [named,fatherLabel,husbandLabel]
theorem remaining (c : Candidate) :
    named «samson» c ∧ fatherLabel «manoah» c ∧ ¬husbandLabel «delilah» c ↔ c = sameFatherName := by
  cases c <;> simp [named,fatherLabel,husbandLabel]

end Talmud.SamsonDescriptors
