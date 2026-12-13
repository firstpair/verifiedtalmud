import VerifiedTalmud.Catalog
/-! Gittin 57b:6–7. Bound both the status terms and the ancestry reports to this teaching. -/
namespace Talmud.ResidentAndConvert
open Catalog

def firstClause : List String := ["נעמן", "גר", "תושב", "היה"]
def secondClause : List String := ["נבוזראדן", "גר", "צדק", "היה"]

def wording (p : Person) (s : List String) :=
  (p = «naaman» ∧ s = firstClause) ∨ (p = «nebuzaradan» ∧ s = secondClause)
theorem status (p : Person) (s : List String) (h : wording p s) :
    (s.drop 1).take 1 = ["גר"] ∧ (s[2]? = some "תושב" ↔ p = «naaman») ∧
    (s[2]? = some "צדק" ↔ p = «nebuzaradan») := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
inductive Activity where | study | teachChildren | publicTeaching
open Activity
def account (a : Person) (v : Activity) :=
  a = «haman» ∧ v = study ∨ a = «sisera» ∧ v = teachChildren ∨ a = «sennacherib» ∧ v = publicTeaching
def identified (a t : Person) := account a publicTeaching ∧ (t = «shemaya-the-teacher» ∨ t = «avtalyon»)
theorem pair (a : Person) :
    identified a «shemaya-the-teacher» ∧ identified a «avtalyon» ↔ a = «sennacherib» := by simp [identified, account]
theorem different (a t : Person) (h : identified a t) :
    a ≠ «haman» ∧ a ≠ «sisera» ∧ ¬ account a teachChildren := by
  have e : a = «sennacherib» := by simpa [account] using h.1
  subst a
  exact ⟨by decide,by decide,by simp [account,show «sennacherib» ≠ «sisera» by decide]⟩

end Talmud.ResidentAndConvert
