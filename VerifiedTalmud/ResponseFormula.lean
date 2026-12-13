import VerifiedTalmud.Catalog

namespace Talmud.ResponseFormula
open Catalog

/- SOURCE: Yoma 73a:17.
MODELING: Compare the full reported formula with Rabbi Yehuda's permission to omit the introduction. Assume the substantive response is retained under both tests. -/

def full (preface : Prop) (content : Prop) := preface ∧ content

def shorter (p : Person) (content : Prop) := p=«rabbi-yehudah-b-ilai» ∧ content

theorem effectOfOmission (preface : Prop) (content : Prop) : ¬(full preface content ↔ shorter «rabbi-yehudah-b-ilai» content) ↔ content ∧ ¬preface := by
  unfold full shorter at *
  grind

theorem contentStillRequired (preface : Prop) (content : Prop) : ¬full preface content ∧ ¬shorter «rabbi-yehudah-b-ilai» content ↔ ¬content := by
  unfold full shorter at *
  grind

end Talmud.ResponseFormula
