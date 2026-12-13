import VerifiedTalmud.Catalog

namespace Talmud.ImpurityThirty
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 3:3:1–2.
MODELING: Day thirty only. Count days nominally invalidated under Eliezer’s distinction between an implicit and explicit term. Do not infer a completion date from those counts. The Gemara discusses how the seventh day counts separately. -/

def loss (p : Person) (explicitTerm : Bool) : Nat :=
  if p = Person.eliezer ∧ explicitTerm=false then 7 else 30

theorem discriminate (cap : Nat) :
    (loss Person.eliezer false ≤ cap ∧ ¬loss Person.eliezer true ≤ cap) ↔
    7 ≤ cap ∧ cap < 30 := by
  simp [loss]

theorem pooled (implicitCount explicitCount : Nat) :
    implicitCount * loss Person.eliezer false + explicitCount * loss Person.eliezer true
      + 23*implicitCount = 30*(implicitCount+explicitCount) := by
  simp [loss]
  omega

theorem recover (a b c d : Nat) (n : a+b=c+d)
    (h : a*loss Person.eliezer false+b*loss Person.eliezer true =
         c*loss Person.eliezer false+d*loss Person.eliezer true) :
    a=c ∧ b=d := by
  simp [loss] at h
  omega

end Talmud.ImpurityThirty
