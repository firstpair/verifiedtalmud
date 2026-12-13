import VerifiedTalmud.Catalog
/-! Sotah 47a:18. Use the three designations in their printed
order. Strip only the prefixed conjunction from the second given name
when comparing names. The last designation is an epithet, not parentage. -/
namespace Talmud.DinaiNames
open Catalog

def primaryName : List String := ["אליעזר", "בן", "דינאי"]
def otherName : List String := ["ותחינה", "בן", "פרישה"]
def epithet : List String := ["בן", "הרצחן"]

def refers (s : List String) (p : Person) :=
  p = «eliezer-ben-dinai» ∧ (s = primaryName ∨ s = otherName ∨ s = epithet)
theorem three : [primaryName,otherName,epithet].Nodup ∧
    primaryName.length = otherName.length ∧ epithet.length < otherName.length := by decide
theorem shorter (s : List String) (h : refers s «eliezer-ben-dinai») :
    s.length < 3 ↔ s = epithet := by
  rcases h.2 with rfl|rfl|rfl <;> decide
theorem ambiguous : ∃ a b, refers a «eliezer-ben-dinai» ∧ refers b «eliezer-ben-dinai» ∧ a ≠ b ∧ a.length = b.length :=
  ⟨primaryName,otherName,by simp [refers],by simp [refers],by decide,by decide⟩
theorem noSingleLabel : ¬∃ f : Person → List String, ∀ s, refers s «eliezer-ben-dinai» → f «eliezer-ben-dinai» = s := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,x,y,z,_⟩ := ambiguous
  exact z ((h a x).symm.trans (h b y))

end Talmud.DinaiNames
