import VerifiedTalmud.Catalog
/-! 85b:10–11. Test the two spelling changes against the printed words. -/
namespace Talmud.TwoYodOmissions
open Catalog

def a : List String := ["אמר", "אביי", "האי", "מאן", "דכתב", "גיטא", "לא", "לכתוב", "ודין", "דמשמע", "ודין", "אלא", "ודן"]
def b : List String := ["ולא", "לכתוב", "איגרת", "דמשמע", "איגרת", "אלא", "אגרת"]

def spellings (p : Person) := if p = «abaye» then [(a[8]!,a[12]!),(b[2]!,b[6]!)] else []
def removeYod (s : String) := s.toList.filter (· != 'י')
theorem pairs : spellings «abaye» = [("ודין","ודן"),("איגרת","אגרת")] := by decide
theorem operation (x y : String) (h : (x,y) ∈ spellings «abaye») :
    removeYod x = y.toList ∧ x.length = y.length + 1 ∧ 'י' ∉ y.toList := by
  rw [pairs] at h
  simp at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
theorem position : a[8]!.toList[2]? = some 'י' ∧ b[2]!.toList[1]? = some 'י' ∧
    a[8]!.toList[1]? ≠ some 'י' ∧ b[2]!.toList[2]? ≠ some 'י' ∧ (spellings «abaye»).length = 2 := by decide

end Talmud.TwoYodOmissions
