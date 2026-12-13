import VerifiedTalmud.Catalog
/-! SOURCE Moed Katan 5a:13–16. MODELING Dates stand for relative order only. A textual allusion need not be the origin of the practice. -/
namespace Talmud.PriorTradition
open Catalog

def first : List String := ["טומאה", "קוראה", "לו", "ואומרת", "לו", "פרוש"]
def second : List String := ["טומאה", "קוראה", "לו", "ואומרת", "לו", "פרוש"]

def history (prophet : Person) (learned cited : Nat) := prophet = «ezekiel» ∧ learned < cited
def support (speaker prophet : Person) (verse : Nat) := speaker = «rabbi-shimon-b-pazzi» ∧ prophet = «ezekiel» ∧ verse = 15
theorem earlier (a b : Nat) (h : history «ezekiel» a b) (q : support «rabbi-shimon-b-pazzi» «ezekiel» 15) :
    ∃ t, t < b ∧ a ≤ t ∧ support «rabbi-shimon-b-pazzi» «ezekiel» 15 := ⟨a,h.2,Nat.le_refl _,q⟩
theorem noDate (b : Nat) (h : 2 ≤ b) : ∃ x y, history «ezekiel» x b ∧ history «ezekiel» y b ∧ x ≠ y :=
  ⟨0,1,⟨rfl,by omega⟩,⟨rfl,by omega⟩,by decide⟩
theorem repeatedWarning : first = second ∧ first.length = 6 ∧
    first.getLast? = some "פרוש" := by decide

end Talmud.PriorTradition
