import VerifiedTalmud.Catalog
/-! 118b:17–18. The first flag marks Rabbi Yoḥanan’s view (otherwise Rav’s), the second asks about rendering food susceptible rather than imparting impurity. For Rabbi Yoḥanan susceptibility is the first stage of impurity, so a handle counts for it as for impurity; for Rav it counts only for impurity. The names come from 118b:14–16 and the baraita in 118b:18. The first flag marks produce detached from the ground, the second asks about susceptibility rather than impurity. The baraita, which supports Rabbi Yoḥanan, says that just as produce receives impurity only once detached, so it is rendered susceptible only once detached. -/
namespace Talmud.HandleForSusceptibilityAndDetachment
open Catalog

def paragraph17 : List String := ["איבעית", "אימא", "סברא", "מר", "סבר", "הכשר", "תחלת", "טומאה", "הוא", "ומר", "סבר", "הכשר", "לאו", "תחלת", "טומאה", "הוא"]
def paragraph18 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "כשם", "שיש", "יד", "לטומאה", "כך", "יש", "יד", "להכשר", "וכשם", "שאין", "מקבלין", "טומאה", "אלא", "לכשיתלשו", "כך", "אין", "מקבלין", "הכשר", "אלא", "עד", "שיתלשו"]

def words : List String := paragraph17 ++ paragraph18
abbrev handleCounts (yochanan forSusceptibility : Bool) : Bool := !forSusceptibility || yochanan
abbrev receives (detached forSusceptibility : Bool) : Bool := if forSusceptibility then detached else detached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 3 = ["כוותיה", "דרבי", "יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["מר", "סבר", "הכשר", "תחלת", "טומאה", "הוא"]) ∧
    (handleCounts true true = true ∧ handleCounts false true = false ∧ handleCounts y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 7 = ["כך", "אין", "מקבלין", "הכשר", "אלא", "עד", "שיתלשו"]) ∧
    (receives false s = false ∧ receives true true = receives true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HandleForSusceptibilityAndDetachment
