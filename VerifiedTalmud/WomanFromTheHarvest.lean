import VerifiedTalmud.Catalog
/-! 116b:5–6. The flags mark a woman coming from the grain harvest, testimony in the same country, and Beit Hillel’s first view. They first accepted it only from the harvest and in the same country; later all such cases. Beit Shammai include grain harvest, olive harvest, grape harvest and travel between countries; the harvest was mentioned only because it happened. Beit Hillel retracted. -/
namespace Talmud.WomanFromTheHarvest
open Catalog

def paragraph5 : List String := ["מתני׳", "בית", "הלל", "אומרים", "לא", "שמענו", "אלא", "בבאה", "מן", "הקציר", "ובאותה", "מדינה", "וכמעשה", "שהיה"]
def paragraph6 : List String := ["אמרו", "להם", "בית", "שמאי", "אחת", "הבאה", "מן", "הקציר", "ואחת", "הבאה", "מן", "הזיתים", "ואחת", "הבאה", "מן", "הבציר", "ואחת", "הבאה", "ממדינה", "למדינה", "לא", "דברו", "חכמים", "בקציר", "אלא", "בהווה", "חזרו", "בית", "הלל", "להורות", "כבית", "שמאי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev believed (fromHarvest sameCountry hillelEarly : Bool) := if hillelEarly then fromHarvest && sameCountry else true
abbrev situations (grain olives grapes travel : Nat) : Nat := grain + olives + grapes + travel

theorem textualCase (h s : Bool) :
    ((words.drop 4).take 6 = ["לא", "שמענו", "אלא", "בבאה", "מן", "הקציר"]) ∧
    (believed h s true = (h && s) ∧ believed h s false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (a b c e : Nat) :
    ((words.drop 34).take 6 = ["לא", "דברו", "חכמים", "בקציר", "אלא", "בהווה"]) ∧
    (situations 1 1 1 1 = 4 ∧ situations a b c e = e + c + b + a) := by
  refine ⟨by decide, ?_⟩
  unfold situations
  omega

end Talmud.WomanFromTheHarvest
