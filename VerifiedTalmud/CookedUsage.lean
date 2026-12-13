import VerifiedTalmud.Catalog

namespace Talmud.CookedUsage
open Catalog

/- SOURCE: Nedarim 49a:1–5.
MODELING: Only the use of cooked for roast. Model the local-usage answer separately from the proposed rule that follows scriptural wording. The verse is support rather than a necessary premise in the reply. -/

def dialect (teacher : Person) (callsCooked forbidden : Prop) :=
  teacher = «rabbi-yoshiah» ∧ (forbidden ↔ callsCooked)

def byUsage (callsCooked forbidden : Prop) := forbidden ↔ callsCooked

theorem sharedRule (a b : Prop) :
    (dialect «rabbi-yoshiah» a True ∧ byUsage b False) ↔ a ∧ ¬ b := by
  simp [dialect, byUsage]

theorem localVersusFixed (usage verse : Prop) :
    (∃ f, dialect «rabbi-yoshiah» usage f ∧ (f ↔ verse)) ↔ (usage ↔ verse) := by
  constructor
  · rintro ⟨f,h,k⟩
    exact h.2.symm.trans k
  · exact fun h => ⟨usage,⟨rfl,Iff.rfl⟩,h⟩

theorem counterexample (a b : Prop) (h : dialect «rabbi-yoshiah» a True)
    (k : byUsage b False) :
    ¬ ∃ uniform : Prop, (uniform ↔ a) ∧ (uniform ↔ b) := by
  rintro ⟨_,u,v⟩
  obtain ⟨ha,hb⟩ := (sharedRule a b).mp ⟨h,k⟩
  exact hb (v.mp (u.mpr ha))

end Talmud.CookedUsage
