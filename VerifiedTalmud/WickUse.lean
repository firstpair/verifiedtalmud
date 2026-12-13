import VerifiedTalmud.Catalog

namespace Talmud.WickUse
open Catalog

/- SOURCE: Jerusalem Shabbat 2:1:18.
MODELING: Ada is the questioner. His occupation and the liquid are not inferred from the English. Compare a two-condition account of taking a wick with the mistaken one-condition account. Concerns do not establish a theft.
The text reads רבי לייא and the English renders Ila. The name indexes the local reading only. -/

def takes (insignificant concern : Prop) := insignificant ∧ ¬ concern
def recordOf (questioner first second : Person) (small worryA worryB : Prop) :=
  questioner = «ada-the-nurse» ∧ first = «rabbi-ammi» ∧ second = «rabbi-ila-jerusalem» ∧
  takes small worryA ∧ ¬ takes small worryB

theorem inferConcern (s a b : Prop) :
    recordOf «ada-the-nurse» «rabbi-ammi» «rabbi-ila-jerusalem» s a b ↔
    s ∧ ¬ a ∧ b := by
  simp only [recordOf,takes,true_and]
  constructor
  · rintro ⟨⟨hs,ha⟩,h⟩
    exact ⟨hs,ha,Classical.byContradiction (fun hb => h ⟨hs,hb⟩)⟩
  · rintro ⟨hs,ha,hb⟩
    exact ⟨⟨hs,ha⟩,fun x => x.2 hb⟩

theorem singleFactorFails (s c : Prop) :
    ¬ recordOf «ada-the-nurse» «rabbi-ammi» «rabbi-ila-jerusalem» s c c := by
  rw [inferConcern]
  exact fun h => h.2.1 h.2.2

theorem compatible (s : Prop) :
    (∃ a b, recordOf «ada-the-nurse» «rabbi-ammi» «rabbi-ila-jerusalem» s a b) ↔ s := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ((inferConcern s a b).mp h).1
  · intro h
    exact ⟨False,True,(inferConcern _ _ _).mpr ⟨h, id, trivial⟩⟩

end Talmud.WickUse
