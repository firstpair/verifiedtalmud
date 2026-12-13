import VerifiedTalmud.Catalog
/-! 15b:10–11. TEXT AND DISTINCTION Parse the heading of Psalm 3 and separate the two purposes of recitation discussed for Joshua ben Levi. -/
namespace Talmud.PsalmFlight
open Catalog

def title : List String := ["מזמור", "לדוד", "בברחו", "מפני", "אבשלום", "בנו"]

def role (x : String) : Option Person :=
  if x = "לדוד" then some «king-david» else if x = "אבשלום" then some «absalom» else none

theorem heading :
    title.filterMap role = [«king-david»,«absalom»] ∧ title.filterMap role ≠ [«absalom»,«king-david»] ∧
    title[2]? = some "בברחו" := by decide

inductive Aim where | guard | cure deriving DecidableEq
def approved (p : Person) (a : Aim) := p = «rabbi-yehoshua-b-levi» ∧ a = .guard

theorem reconcile (a b : Aim) :
    (approved «rabbi-yehoshua-b-levi» a ∧ ¬approved «rabbi-yehoshua-b-levi» b) ↔ a = .guard ∧ b = .cure := by
  cases a <;> cases b <;> simp [approved]

end Talmud.PsalmFlight
