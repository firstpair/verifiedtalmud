import VerifiedTalmud.Catalog
/-! Megillah 12b:18–19 and 13a:2. DISPUTE: descent on
both sides versus religious identification. MODEL: Hebrew labels are
observations, and their possible grounds are explicitly limited here
to two interpretations. The rival families' claims are separate. -/
namespace Talmud.MordecaiClaims
open Catalog

inductive Tribe | judah | benjamin deriving DecidableEq
structure Background where
  father : Tribe
  mother : Tribe
  rejectsIdolatry : Bool

def parents (via speaker p : Person) (x : Background) :=
  via=«rabbah-bar-bar-chanah» ∧ speaker=«rabbi-yehoshua-b-levi» ∧ p=«mordekhai» ∧ x.father=.benjamin ∧ x.mother=.judah
def religious (a p : Person) (x : Background) :=
  a=«rabbi-yochanan-b-napacha» ∧ p=«mordekhai» ∧ x.father=.benjamin ∧ x.rejectsIdolatry=true

def possible (p : Person) (x : Background) :=
  parents «rabbah-bar-bar-chanah» «rabbi-yehoshua-b-levi» p x ∨ religious «rabbi-yochanan-b-napacha» p x

theorem alternatives (x : Background) :
    possible «mordekhai» x ↔ x.father=.benjamin ∧ (x.mother=.judah ∨ x.rejectsIdolatry=true) := by
  simp [possible,parents,religious,and_or_left]

theorem compatible :
    ∃ x, parents «rabbah-bar-bar-chanah» «rabbi-yehoshua-b-levi» «mordekhai» x ∧ religious «rabbi-yochanan-b-napacha» «mordekhai» x := by
  exact ⟨⟨.benjamin,.judah,true⟩,by simp [parents,religious]⟩

theorem different :
    ∃ x, religious «rabbi-yochanan-b-napacha» «mordekhai» x ∧ ¬parents «rabbah-bar-bar-chanah» «rabbi-yehoshua-b-levi» «mordekhai» x := by
  exact ⟨⟨.benjamin,.benjamin,true⟩,by simp [religious,parents]⟩

theorem maternal (x : Background) (n : x.rejectsIdolatry=false) :
    possible «mordekhai» x ↔ parents «rabbah-bar-bar-chanah» «rabbi-yehoshua-b-levi» «mordekhai» x := by
  simp [possible,religious,n]

end Talmud.MordecaiClaims
