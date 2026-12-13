import VerifiedTalmud.Catalog

namespace Talmud.TitheDeclaration
open Catalog

/- SOURCE: Jerusalem Maaser Sheni 5:5:1,3–5. Two scopes for failures
that bar the declaration. Aha bar Pappa tests the wider scope before
Zeira. Also compare Meir and Yose on cities with common land.
MODELING: The order of the phylacteries is one obligation outside the
paragraph. Strict times rule out simultaneous acts. Passing a single
screen is not sufficient for permission to declare. -/

structure Record where
  first : Nat
  second : Nat
  hand : Nat
  head : Nat
  restOfPassage : Prop
  restOutside : Prop

def narrow (r : Record) := r.first < r.second ∧ r.restOfPassage
def wide (r : Record) := narrow r ∧ r.hand < r.head ∧ r.restOutside

def question (asker respondent : Person) (r : Record) :=
  asker = «rebbi-ahai-b-pappaios» ∧ respondent = «rav-zera» ∧ r.head < r.hand

theorem separatingTest (r : Record) (h : question «rebbi-ahai-b-pappaios» «rav-zera» r) :
    ¬ wide r ∧ ((¬ (wide r ↔ narrow r)) ↔ narrow r) := by
  have hw : ¬ wide r := fun w => Nat.lt_asymm h.2.2 w.2.1
  simp [hw]

theorem isolatedFailure (a b : Nat) :
    ∃ r, question «rebbi-ahai-b-pappaios» «rav-zera» r ∧ r.first = a ∧ r.head = b ∧
      narrow r ∧ r.restOutside ∧ ¬ wide r := by
  let r : Record := ⟨a,a+1,b+1,b,True,True⟩
  have q : question «rebbi-ahai-b-pappaios» «rav-zera» r := ⟨rfl,rfl,Nat.lt_succ_self _⟩
  exact ⟨r,q,rfl,rfl,⟨Nat.lt_succ_self _, trivial⟩,trivial,(separatingTest r q).1⟩

theorem repair (r : Record) (h : question «rebbi-ahai-b-pappaios» «rav-zera» r) :
    wide {r with hand := r.head, head := r.hand} ↔ narrow r ∧ r.restOutside := by
  simp [wide, narrow, h.2.2]

theorem reversedTithes (r : Record) (h : r.second < r.first) :
    ¬ narrow r ∧ ¬ wide r := by
  exact ⟨fun a => Nat.lt_asymm h a.1,fun a => Nat.lt_asymm h a.1.1⟩

-- Only the disputed land qualification, before discontinuance.
def share (authority : Person) (allotment cities : Prop) :=
  allotment ∨ (authority = «rabbi-yose-b-chalafta» ∧ cities)

theorem cityException (a c : Prop) :
    (share «rabbi-yose-b-chalafta» a c ∧ ¬ share «rabbi-meir» a c) ↔ ¬ a ∧ c := by
  simp [share, «rabbi-yose-b-chalafta», «rabbi-meir»]
  grind

theorem combinedScreens (a c : Prop) (r : Record)
    (h : question «rebbi-ahai-b-pappaios» «rav-zera» r) :
    ((share «rabbi-yose-b-chalafta» a c ∧ narrow r) ∧
     ¬ (share «rabbi-meir» a c ∧ narrow r) ∧ ¬ wide r) ↔
      ¬ a ∧ c ∧ narrow r := by
  have hw := (separatingTest r h).1
  have hs := cityException a c
  grind

end Talmud.TitheDeclaration
