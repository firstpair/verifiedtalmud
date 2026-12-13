import VerifiedTalmud.Catalog
/-! Bava Batra 91a:15. SOURCE: three consecutive kinship
reports. MODEL: a finite relation of subject, role and person, not
an exhaustive genealogy. Test which projections preserve information. -/
namespace Talmud.SamsonKin
open Catalog

def family : List String := ["אמיה", "דדוד", "נצבת", "בת", "עדאל", "שמה", "אמיה", "דשמשון", "צללפונית", "ואחתיה", "נשיין"]

inductive Role | mother | sister deriving DecidableEq

def relation (subject : Person) (role : Role) (relative : Person) :=
  (subject=«king-david» ∧ role=.mother ∧ relative=«natzvat-daughter-of-adael») ∨
  (subject=«samson» ∧ role=.mother ∧ relative=«tzelelponit») ∨
  (subject=«samson» ∧ role=.sister ∧ relative=«nashyan»)

theorem unique (p x y : Person) (r : Role) (h : relation p r x) (k : relation p r y) :
    x=y := by
  have distinct : «king-david» ≠ «samson» := by decide
  unfold relation at *
  grind

theorem missing (p : Person) :
    (∃ x y, relation p .mother x ∧ relation p .sister y) ↔ p=«samson» := by
  constructor
  · rintro ⟨x,y,_,h⟩
    simp [relation] at h
    exact h.1
  · rintro rfl
    exact ⟨«tzelelponit»,«nashyan»,by simp [relation]⟩

theorem noSubject :
    ¬ ∃ f : Role → Person, f .mother=«natzvat-daughter-of-adael» ∧ f .mother=«tzelelponit» := by
  rintro ⟨f,h,j⟩
  exact (by decide : «natzvat-daughter-of-adael» ≠ «tzelelponit») (h.symm.trans j)

theorem noRole :
    ¬ ∃ f : Person → Person, f «samson»=«tzelelponit» ∧ f «samson»=«nashyan» := by
  rintro ⟨f,h,j⟩
  exact (by decide : «tzelelponit» ≠ «nashyan») (h.symm.trans j)

theorem recover (p q x : Person) (r s : Role)
    (h : relation p r x) (k : relation q s x) : p=q ∧ r=s := by
  have a : «natzvat-daughter-of-adael» ≠ «tzelelponit» := by decide
  have b : «natzvat-daughter-of-adael» ≠ «nashyan» := by decide
  have c : «nashyan» ≠ «tzelelponit» := by decide
  unfold relation at *
  grind

theorem siblings (p : Person) (h : relation «samson» .sister p) (m : Person)
    (a : relation «samson» .mother m) : p=«nashyan» ∧ m=«tzelelponit» ∧ p≠m := by
  simp +decide [relation] at *
  subst p; subst m; decide

end Talmud.SamsonKin
