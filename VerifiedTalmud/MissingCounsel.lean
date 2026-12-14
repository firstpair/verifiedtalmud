import VerifiedTalmud.Catalog

namespace Talmud.MissingCounsel
open Catalog

/- SOURCE: Taanit 22b:4–5.
MODELING: Separate Josiah’s failure to consult Jeremiah from the gap between assumed and actual fitness of his generation. The first is a procedural criticism, the second an error in application. -/

def lapse (king adviser : Person) (a b : Prop) := king=«josiah» ∧ adviser=«jeremiah» ∧ a ∧ ¬b

def mistaken (assumed : Prop) (fit : Prop) := assumed ∧ ¬fit

theorem correctInferenceInsufficient (obliged : Prop) (consulted : Prop) (assumed : Prop) (fit : Prop) : obliged → ¬consulted → fit → lapse «josiah» «jeremiah» obliged consulted ∧ ¬mistaken assumed fit := by
  unfold lapse mistaken at *
  grind

theorem logicalIndependence  : (mistaken True False ∧ ¬lapse «josiah» «jeremiah» True True) ∧ (lapse «josiah» «jeremiah» True False ∧ ¬mistaken True True) := by
  unfold lapse mistaken at *
  grind

end Talmud.MissingCounsel
