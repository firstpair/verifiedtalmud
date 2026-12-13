import VerifiedTalmud.Catalog

namespace Talmud.FormBlanks
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:2:1.
MODELING: Count placeholders in correctly prepared templates for divorce, loan and sale. Judah disallows all three prewritten forms and Eleazar permits the latter two. Use the usual Mishnaic identification of the unqualified Eleazar. -/

def blanks (d l s : Nat) := 3*d+4*l+5*s
def accepted (p : Person) (l s : Nat) :=
  if p=«rabbi-elazar-b-shamua» then l+s else 0

theorem gap (l s : Nat) :
    accepted «rabbi-elazar-b-shamua» l s - accepted «rabbi-yehudah-b-ilai» l s = l+s := by
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-elazar-b-shamua» := by decide
  simp [accepted,n]

theorem recover (a b c x y z : Nat) (count : a+b+c=x+y+z)
    (same : blanks a b c=blanks x y z)
    (ok : accepted «rabbi-elazar-b-shamua» b c=accepted «rabbi-elazar-b-shamua» y z) :
    a=x ∧ b=y ∧ c=z := by
  simp [accepted] at ok
  unfold blanks at same
  omega

theorem ambiguity :
    blanks 1 0 1=blanks 0 2 0 ∧
    accepted «rabbi-elazar-b-shamua» 0 1 ≠ accepted «rabbi-elazar-b-shamua» 2 0 := by
  simp [blanks,accepted]

end Talmud.FormBlanks
