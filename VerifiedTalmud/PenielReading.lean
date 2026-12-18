import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 58a:14. Resh Lakish explains the woman’s name in two parts. Compare source fragments without turning wordplay into etymology. -/
namespace Talmud.PenielReading
open Catalog

def fullName : List String := ["וצפנת", "בת", "פניאל"]
def givenName : List String := ["צפנת"]
def patronymic : List String := ["בת", "פניאל"]

def parts (p : Person) := p = «tsafenat-bat-peniel» ∧ fullName = ["וצפנת"] ++ patronymic ∧ givenName = ["צפנת"]

def attribution14 : List String := ["אמר", "ריש", "לקיש", "מעשה", "באשה", "אחת", "וצפנת", "בת", "פניאל", "שמה", "צפנת", "שהכל", "צופין", "ביופיה", "בת", "פניאל", "בתו", "של", "כהן", "גדול", "ששימש", "לפני", "ולפנים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution14.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem reassembly : (participant «rabbi-shimon-b-lakish» = true) ∧
    (parts «tsafenat-bat-peniel») := by
  refine ⟨by decide, ?_⟩
  constructor
  · rfl
  · decide

theorem boundary (a b : List String) (h : parts «tsafenat-bat-peniel») (e : a ++ b = fullName) (n : a.length = 1) :
    (participant «rabbi-shimon-b-lakish» = true) ∧
    (a = ["וצפנת"] ∧ b = patronymic) := by
  refine ⟨by decide, ?_⟩
  rw [h.2.1] at e
  have len : a.length = ["וצפנת"].length := by rw [n]; decide
  exact List.append_inj e len

end Talmud.PenielReading
