import VerifiedTalmud.Catalog
/-! 41b:17–18. The first flag says the slaughterer has a wife, the second that he says “for my wife’s offering”. The offering is an obligation, so slaughter in its name is valid when he has no wife. Rabbi Elazar is taken to be the Amora Rabbi Elazar ben Pedat, who speaks with Rabbi Abbahu here. Rabbi Elazar limits the ruling to one without a wife; Rabbi Abbahu explains that the concern applies when he says “for my wife’s burnt offering”. -/
namespace Talmud.OfferingForMyWife
open Catalog

def paragraph17 : List String := ["ושאינו", "נידר", "ונידב", "לאתויי", "עולת", "יולדת"]
def paragraph18 : List String := ["א\"ר", "אלעזר", "לא", "שנו", "אלא", "שאין", "לו", "אשה", "אבל", "יש", "לו", "אשה", "אימר", "לשמה", "הוא", "עושה", "והא", "לא", "קאמר", "לשם", "עולת", "אשתי", "א\"ר", "אבהו", "באומר", "לשם", "עולת", "אשתי"]

def words : List String := paragraph17 ++ paragraph18
abbrev disqualified (hasWife namesHisWife : Bool) : Bool := hasWife && namesHisWife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  if p = «rabbi-abahu» then decide ((words.drop 29).take 1 = ["אבהו"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 6 = ["ושאינו", "נידר", "ונידב", "לאתויי", "עולת", "יולדת"]) ∧
    (disqualified false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 30).take 4 = ["באומר", "לשם", "עולת", "אשתי"]) ∧
    (disqualified a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OfferingForMyWife
