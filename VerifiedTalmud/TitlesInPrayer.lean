import VerifiedTalmud.Catalog
/-! 12b:2–5. Record two paired endings. Separate the preferred wording during the ten days from Elazar’s allowance for a recitation already made. -/
namespace Talmud.TitlesInPrayer
open Catalog

def ordinary : List String := ["האל", "הקדוש", "ומלך", "אוהב", "צדקה", "ומשפט"]
def royal : List String := ["המלך", "הקדוש", "והמלך", "המשפט"]

def recommendation (speaker : Person) (tenDays : Bool) :=
  if speaker = «rabbah-b-nachmani» ∨ (speaker = «rav» ∧ tenDays) then royal else ordinary
def acceptedForm (teacher : Person) (first : List String) :=
  first = royal.take 2 ∨ (teacher = «rabbi-elazar-b-pedat» ∧ first = ordinary.take 2)

theorem agreement (d : Bool) :
    recommendation «rav» d = recommendation «rabbah-b-nachmani» d ↔ d = true := by
  cases d <;> unfold recommendation <;> decide

theorem otherDays (d : Bool) :
    recommendation «rav» d = recommendation «rav-yosef-b-chiyya» d ↔ d = false := by
  cases d <;> unfold recommendation <;> decide

theorem alternate : acceptedForm «rabbi-elazar-b-pedat» ((recommendation «rav-yosef-b-chiyya» true).take 2) ∧
    (recommendation «rav-yosef-b-chiyya» true).take 2 ≠ (recommendation «rabbah-b-nachmani» true).take 2 := by
  unfold acceptedForm recommendation
  decide

end Talmud.TitlesInPrayer
