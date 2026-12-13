import VerifiedTalmud.Catalog

namespace Talmud.RecoveredOpinion
open Catalog

/- SOURCE: Menachot 18a:4–10.
MODELING: Compare logical strength of two reports in the final reconstruction, not a final ruling on the offering. A view is represented by whether it finds the offering unfit. The domain includes the two expressly contrasted voices. -/

def recalled (p : Person) (invalid : Person → Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ ∀ who, invalid who
def learned (p dissenter : Person) (invalid : Person → Prop) :=
  p = «rabbi-elazar-b-shamua» ∧ dissenter = Person.eliezer ∧
  ¬ invalid p ∧ invalid dissenter

theorem noConsensus (v : Person → Prop)
    (h : learned «rabbi-elazar-b-shamua» Person.eliezer v) :
    ¬ recalled «rabbi-yehudah-b-ilai» v := by
  exact fun k => h.2.2.1 (k.2 _)

theorem recovered (a b : Person → Prop) (x : recalled «rabbi-yehudah-b-ilai» a)
    (y : learned «rabbi-elazar-b-shamua» Person.eliezer b) :
    (∃ p, a p ∧ b p) ∧ (∃ q, a q ∧ ¬ b q) := by
  exact ⟨⟨_,x.2 _,y.2.2.2⟩,⟨_,x.2 _,y.2.2.1⟩⟩

theorem possible :
    ∃ v, learned «rabbi-elazar-b-shamua» Person.eliezer v ∧
      ¬ recalled «rabbi-yehudah-b-ilai» v := by
  have h : learned «rabbi-elazar-b-shamua» Person.eliezer (fun p => p = Person.eliezer) :=
    ⟨rfl,rfl,by decide,rfl⟩
  exact ⟨_,h,noConsensus _ h⟩

end Talmud.RecoveredOpinion
