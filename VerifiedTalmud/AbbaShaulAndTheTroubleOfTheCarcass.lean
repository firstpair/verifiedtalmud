import VerifiedTalmud.Catalog
/-! 11a:1–3. The flags mark witnesses that it was mauled by force and the mauling itself. With both he is exempt; Abba Shaul instead has him bring the carcass to court. The first flag marks the party (true for the damager, false for the injured party); the second marks Abba Shaul’s view. All agree the loss of value falls on the injured party; they dispute who bears the trouble of the carcass: for Abba Shaul the damager, for the Rabbis the injured party. -/
namespace Talmud.AbbaShaulAndTheTroubleOfTheCarcass
open Catalog

def paragraph1 : List String := ["יביא", "עדים", "שנטרפה", "באונס", "ופטור", "אבא", "שאול", "אומר", "יביא", "עדודה", "לב\"ד"]
def paragraph2 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "פחת", "נבילה", "דניזק", "הוי", "ומר", "סבר", "דמזיק", "הוי"]
def paragraph3 : List String := ["לא", "דכ\"ע", "דניזק", "והכא", "בטורח", "נבילה", "קמיפלגי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev exempt (witnessesToForce mauled : Bool) := witnessesToForce && mauled
abbrev damagerBearsBother (damager abbaShaulView : Bool) := damager == abbaShaulView

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 5).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (w m : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 0).take 5 = ["יביא", "עדים", "שנטרפה", "באונס", "ופטור"]) ∧
    (exempt true true = true ∧ exempt false m = false ∧ exempt w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 25).take 7 = ["לא", "דכ\"ע", "דניזק", "והכא", "בטורח", "נבילה", "קמיפלגי"]) ∧
    (damagerBearsBother true true = true ∧ damagerBearsBother false false = true ∧ damagerBearsBother true false = false ∧ damagerBearsBother d d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AbbaShaulAndTheTroubleOfTheCarcass
