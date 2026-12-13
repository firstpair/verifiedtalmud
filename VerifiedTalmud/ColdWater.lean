import VerifiedTalmud.Catalog

namespace Talmud.ColdWater
open Catalog

/- SOURCE: Jerusalem Yoma 3:5:4.
MODELING: Model only the logical distinction between direct and
derivative fire, and the separate concern about appearances.
The Hebrew question names the Day of Atonement where the English
has Sabbath. No physical procedure is modeled. -/

def distinguishes (teacher : Person) (direct derived : Prop) :=
  teacher = «rabbi-yehudah-b-ilai» ∧ direct ∧ ¬ derived

def otherView (direct derived : Prop) := direct ↔ derived

theorem disagreement (d e : Prop) (h : d) :
    distinguishes «rabbi-yehudah-b-ilai» d e ↔ ¬ otherView d e := by
  simp [distinguishes,otherView,h]

theorem alternativeExplanation (d : Prop) :
    (∃ e, distinguishes «rabbi-yehudah-b-ilai» d e) ↔ d := by
  exact ⟨fun ⟨_,h⟩ => h.2.1,fun h => ⟨False,rfl,h,id⟩⟩

def impression (a b : Person) (seen risk : Prop) :=
  a = «rebbi-joshua-b-abin» ∧ b = «rabbi-simon» ∧ (seen → risk)

theorem inferenceLimit (risk : Prop) :
    (∀ shown, impression «rebbi-joshua-b-abin» «rabbi-simon» shown risk → ¬ shown) ↔
      ¬ risk := by
  exact ⟨fun h r => h True ⟨rfl,rfl,fun _ => r⟩ trivial,fun n _ h s => n (h.2.2 s)⟩

theorem independentGrounds (d e seen : Prop) :
    (∃ risk, distinguishes «rabbi-yehudah-b-ilai» d e ∧
      impression «rebbi-joshua-b-abin» «rabbi-simon» seen risk ∧ ¬ risk) ↔
      d ∧ ¬ e ∧ ¬ seen := by
  constructor
  · rintro ⟨_,h,k,n⟩
    exact ⟨h.2.1,h.2.2,fun s => n (k.2.2 s)⟩
  · rintro ⟨a,b,c⟩
    exact ⟨False,⟨rfl,a,b⟩,⟨rfl,rfl,c⟩,id⟩

end Talmud.ColdWater
