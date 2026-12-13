import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 12a:3. The ark is hidden under Josiah. Eleazar's verbal links include the jar and anointing oil. Rav Pappa offers pure balsam for Jehoahaz.
MODEL: implication links for sequestration, a temporal persistence premise and a two-oil alternative. See also 12a:1–2.
-/
namespace Talmud.SequesteredOil
open Catalog

def linked (v : Person) (ark jar staff oil : Prop) :=
  v = «rabbi-elazar-b-pedat» ∧ (ark → jar) ∧ (jar → staff) ∧ (jar → oil)

def hiddenUnder (king : Person) (ark : Prop) := king = «josiah» ∧ ark
def replacement (v king : Person) (balsam : Prop) :=
  v = «rav-pappa» ∧ king = «jehoahaz-of-judah» ∧ balsam

theorem infer (a j s o useOther useOriginal : Prop) (h : hiddenUnder «josiah» a)
    (r : linked «rabbi-elazar-b-pedat» a j s o)
    (absent : o → ¬useOriginal) (limited : useOriginal ∨ useOther) :
    s ∧ replacement «rav-pappa» «jehoahaz-of-judah» useOther := by
  unfold hiddenUnder at h
  unfold linked at r
  unfold replacement
  grind

theorem independentStaff (x y : Prop) :
    (∀ jar oil : Prop, (x → True → jar) → (y → jar → oil) → oil) ↔ x ∧ y := by
  constructor
  · intro h
    exact ⟨h x x (fun t _ => t) (fun _ t => t),h True y (fun _ _ => trivial) (fun t _ => t)⟩
  · rintro ⟨a,b⟩ j o r t
    exact t b (r a trivial)

theorem noIdentification (a j s o : Prop) (h : hiddenUnder «josiah» a)
    (r : linked «rabbi-elazar-b-pedat» a j s o) :
    ∃ ordinary balsam third : Prop, (o → ¬ ordinary) ∧ (ordinary ∨ balsam ∨ third) ∧
      ¬replacement «rav-pappa» «jehoahaz-of-judah» balsam ∧ o ∧ s := by
  unfold linked at r
  unfold hiddenUnder at h
  refine ⟨False,False,True,?_⟩
  simp [replacement]
  grind

end Talmud.SequesteredOil
