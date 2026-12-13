import VerifiedTalmud.Catalog
/-! 58a:14. Resh Lakish explains the woman’s name in two parts. Compare source fragments without turning wordplay into etymology. -/
namespace Talmud.PenielReading
open Catalog

def fullName : List String := ["וצפנת", "בת", "פניאל"]
def givenName : List String := ["צפנת"]
def patronymic : List String := ["בת", "פניאל"]

def parts (p : Person) := p = «tsafenat-bat-peniel» ∧ fullName = ["וצפנת"] ++ patronymic ∧ givenName = ["צפנת"]

theorem reassembly : parts «tsafenat-bat-peniel» := by
  constructor
  · rfl
  · decide

theorem boundary (a b : List String) (h : parts «tsafenat-bat-peniel») (e : a ++ b = fullName) (n : a.length = 1) :
    a = ["וצפנת"] ∧ b = patronymic := by
  rw [h.2.1] at e
  have len : a.length = ["וצפנת"].length := by rw [n]; decide
  exact List.append_inj e len

end Talmud.PenielReading
