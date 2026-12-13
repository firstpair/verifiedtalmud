import VerifiedTalmud.Catalog

namespace Talmud.PreparatoryScope
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:6:2.
MODELING: Use the bracketed passage as transmitted. Model rival proposed illustrations of the extension attributed to Judah, without treating either as an exclusive list of permissions. Include the possibility of a cleaning explanation for an observed act. -/

def exampleOf (p : Person) (spit fire : Prop) :=
  (p = «rav-chisda» ∧ spit) ∨ (p = «rebbi-hananiah-b-rebbi-abbahu» ∧ fire)

theorem discriminate (s f : Prop) :
    (exampleOf «rav-chisda» s f ↔ exampleOf «rebbi-hananiah-b-rebbi-abbahu» s f)
      ↔ (s ↔ f) := by
  have h : «rav-chisda» ≠ «rebbi-hananiah-b-rebbi-abbahu» := by decide
  simp [exampleOf,h,Ne.symm h]

def observes (p : Person) (prep clean : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∧ prep) ∨ clean

theorem ambiguity (clean : Prop) :
    (∀ prep, observes «rabbi-yehudah-b-ilai» prep clean → prep) ↔ ¬clean := by
  constructor
  · exact fun h c => h False (.inr c)
  · unfold observes
    grind

end Talmud.PreparatoryScope
