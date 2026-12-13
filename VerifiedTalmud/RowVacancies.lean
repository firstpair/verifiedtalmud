import VerifiedTalmud.Catalog
/-! 37a:1,9. Each promotion leaves a vacancy behind. Model the flow of people across rows, without imposing a rank inside a row. -/
namespace Talmud.RowVacancies
open Catalog

def restored (teacher : Person) (promoted upSecond upThird new : Nat) :=
  teacher = «abaye» ∧ promoted = upSecond ∧ upSecond = upThird ∧ upThird = new

theorem allMove (a b c : Nat) (h : restored «abaye» 1 a b c) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  unfold restored at h
  omega

theorem numberOfMoves (p a b c : Nat) (h : restored «abaye» p a b c) :
    p+a+b+c = 4*p := by
  unfold restored at h
  omega

theorem shortage (p a b c : Nat) (h : c < p) : ¬ restored «abaye» p a b c := by
  unfold restored
  omega

end Talmud.RowVacancies
