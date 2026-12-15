import VerifiedTalmud.Catalog
/-! 3a:7–8. The flags say a Jew stands over him, that a Jew comes and goes, and that the slaughter is at the outset. When a Jew stands over him he may slaughter even at the outset. When a Jew only comes and goes, Rava allows the slaughter after the fact but not at the outset. -/
namespace Talmud.SamaritanSlaughterWithAJewPresent
open Catalog

def paragraph7 : List String := ["אלא", "אכותי", "הא", "אמרת", "כשישראל", "עומד", "על", "גביו", "שחיט", "אפילו", "לכתחלה", "קשיא"]
def paragraph8 : List String := ["אמר", "רבא", "ויוצא", "ונכנס", "לכתחלה", "לא", "והתנן", "המניח", "עובד", "כוכבים", "בחנותו", "וישראל", "יוצא", "ונכנס", "מותר", "התם", "מי", "קתני", "מניח", "המניח", "קתני", "דיעבד"]

def words : List String := paragraph7 ++ paragraph8
abbrev permitted (standingOver comingGoing initio : Bool) : Bool := standingOver || (comingGoing && !initio)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["כשישראל", "עומד", "על", "גביו", "שחיט", "אפילו", "לכתחלה"]) ∧
    (permitted true c i = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["אמר", "רבא", "ויוצא", "ונכנס", "לכתחלה", "לא"]) ∧
    (permitted false true true = false ∧ permitted false true false = true ∧ permitted false false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SamaritanSlaughterWithAJewPresent
