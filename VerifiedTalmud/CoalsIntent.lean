import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CoalsIntent
open Catalog

/- SOURCE: Keritot 20b:3–4.
MODELING: Rav Ashi counts the intended labor and one disputed consequence. Restrict the comparison to this incident. Rava’s alternative concerns order and does not entail unintended ignition. -/

def total (interpreter authority : Person) (intended : Bool) (n : Nat) :=
  interpreter = «rav-ashi» ∧
  ((authority = «shimon-bar-yochai» ∧ n = if intended then 2 else 1) ∨
   (authority = «rabbi-yehudah-b-ilai» ∧ n = 2))

def attribution3 : List String := ["רבא", "אמר", "להקדים", "איכא", "בינייהו"]
def attribution4 : List String := ["רב", "אשי", "אמר", "כגון", "שנתכוין", "לכבות", "והובערו", "מאיליהן", "ותנא", "קמא", "סבר", "לה", "כרבי", "שמעון", "דאמר", "דבר", "שאין", "מתכוין", "פטור", "ורבי", "אליעזר", "ברבי", "צדוק", "סבר", "לה", "כרבי", "יהודה", "דאמר", "דבר", "שאין", "מתכוין", "חייב"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution3.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-eliezer-b-tzadok-unspecified» then decide ((attribution4.drop 20).take 3 = ["אליעזר", "ברבי", "צדוק"]) else
  false

theorem lostCount (intent : Bool) (x y : Nat)
    (a : total «rav-ashi» «shimon-bar-yochai» intent x)
    (b : total «rav-ashi» «rabbi-yehudah-b-ilai» intent y) :
    (participant «rava» = true ∧
     participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    ((x < y ↔ intent = false) ∧ y ≤ x+1) := by
  refine ⟨by decide, ?_⟩
  have h : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [total,h,Ne.symm h] at a b
  cases intent <;> simp_all

theorem identification (p : Person) (h : total «rav-ashi» p false 1) :
    (participant «rava» = true ∧
     participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    (p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  simp [total] at h
  exact h

end Talmud.CoalsIntent
