import VerifiedTalmud.Catalog
/-! 7a:3–4. Model the reasoning attributed to Aaron in the account transmitted by Benjamin bar Jephet. A possibility of repentance is distinguished from its realization. No endorsement of the act is inferred. -/
namespace Talmud.HurAndAaron
open Catalog

def report : List String := ["א\"ר", "בנימין", "בר", "יפת", "א\"ר", "אלעזר", "ראה", "חור", "שזבוח", "לפניו"]

structure Outlook where
  refusing : Prop
  yielding : Prop
def account (observer precedent : Person) (o : Outlook) :=
  observer = «aaron» ∧ precedent = «chur» ∧ ¬o.refusing ∧ o.yielding
def preserves (o : Outlook) (yielded : Bool) :=
  if yielded then o.yielding else o.refusing
theorem choice (o : Outlook) (h : account «aaron» «chur» o) (b : Bool) :
    preserves o b ↔ b = true := by
  cases b <;> simp [preserves,h.2.2.1,h.2.2.2]
theorem recover (o : Outlook) :
    (∀ b, preserves o b ↔ b = true) ↔ account «aaron» «chur» o := by
  refine ⟨fun h => ⟨rfl,rfl,?_,?_⟩,choice o⟩
  · simpa [preserves] using h false
  · exact (h true).mpr rfl
theorem possibilityOnly (o : Outlook) (h : account «aaron» «chur» o) :
    ∃ actual : Prop, (actual → preserves o true) ∧ ¬actual ∧ preserves o true :=
  ⟨False,fun f => f.elim,id,(choice o h true).mpr rfl⟩

end Talmud.HurAndAaron
