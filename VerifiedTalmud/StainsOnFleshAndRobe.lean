import VerifiedTalmud.Catalog
/-! 57b:1–3. The flags mark a stain adjacent to the genital area, on the heel or big toe, and on the inner leg. Elsewhere, outer or side, she is pure. The first flag marks a stain below the belt, the second a sleeve that reaches the genital area. -/
namespace Talmud.StainsOnFleshAndRobe
open Catalog

def paragraph1 : List String := ["מתני׳", "הרואה", "כתם", "על", "בשרה", "כנגד", "בית", "התורפה", "טמאה", "ושלא", "כנגד", "בית", "התורפה", "טהורה", "על", "עקבה", "ועל", "ראש", "גודלה", "טמאה"]
def paragraph2 : List String := ["על", "שוקה", "ועל", "פרסותיה", "מבפנים", "טמאה", "מבחוץ", "טהורה", "ועל", "הצדדין", "מכאן", "ומכאן", "טהורה"]
def paragraph3 : List String := ["ראתה", "על", "חלוקה", "מן", "החגור", "ולמטה", "טמאה", "מן", "החגור", "ולמעלה", "טהורה", "ראתה", "על", "בית", "יד", "של", "חלוק", "אם", "מגיע", "כנגד", "בית", "התורפה", "טמאה", "ואם", "לאו", "טהורה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev impureStain (adjacent heelOrToe innerLeg : Bool) := adjacent || heelOrToe || innerLeg
abbrev impureRobe (belowBelt sleeveReaches : Bool) := belowBelt || sleeveReaches

theorem textualCase (a h i : Bool) :
    ((words.drop 14).take 6 = ["על", "עקבה", "ועל", "ראש", "גודלה", "טמאה"]) ∧
    (impureStain true h i = true ∧ impureStain false true i = true ∧ (impureStain a h i = false ↔ (a = false ∧ h = false ∧ i = false))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> cases i <;> decide

theorem consequence (s : Bool) :
    ((words.drop 33).take 7 = ["ראתה", "על", "חלוקה", "מן", "החגור", "ולמטה", "טמאה"]) ∧
    (impureRobe false s = s ∧ impureRobe true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StainsOnFleshAndRobe
