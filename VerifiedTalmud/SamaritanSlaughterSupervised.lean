import VerifiedTalmud.Catalog
/-! 3a:3–4. The first flag marks a Jew standing over him throughout and the second that the Samaritan ate an olive-bulk of the meat. The Samaritan is given an olive-bulk of the meat. If he eats it the slaughter is permitted. -/
namespace Talmud.SamaritanSlaughterSupervised
open Catalog

def paragraph3 : List String := ["אביי", "אמר", "הכי", "קתני", "הכל", "שוחטין", "ואפילו", "כותי", "במה", "דברים", "אמורים", "כשישראל", "עומד", "על", "גביו", "אבל", "יוצא", "ונכנס", "לא", "ישחוט"]
def paragraph4 : List String := ["ואם", "שחט", "חותך", "כזית", "בשר", "ונותן", "לו", "אכלו", "מותר", "לאכול", "משחיטתו", "לא", "אכלו", "אסור", "לאכול", "משחיטתו"]

def words : List String := paragraph3 ++ paragraph4
abbrev permitted (standingOver ate : Bool) := standingOver || ate

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 4 = ["כשישראל", "עומד", "על", "גביו"]) ∧
    (permitted true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 9 = ["אכלו", "מותר", "לאכול", "משחיטתו", "לא", "אכלו", "אסור", "לאכול", "משחיטתו"]) ∧
    (permitted false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SamaritanSlaughterSupervised
