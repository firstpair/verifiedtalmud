import VerifiedTalmud.Catalog
/-! 71a:4–6. Yes: he could have taken possession while it was day, so taking possession later does not matter. He does not prohibit even if he took possession, since he could not have done so by day. -/
namespace Talmud.ConvertsPropertyBeforeNightfall
open Catalog

def paragraph4 : List String := ["ה\"ק", "אע\"פ", "שלא", "החזיק", "מבעוד", "יום", "אלא", "משחשיכה", "כיון", "דהוה", "ליה", "להחזיק", "מבעוד", "יום", "אוסר", "משחשיכה", "אע\"פ", "שלא", "החזיק", "ישראל", "אחר", "אינו", "אוסר"]
def paragraph5 : List String := ["אע\"פ", "שלא", "החזיק", "ישראל", "אחר", "ולא", "מיבעיא", "כי", "החזיק", "אדרבה", "כי", "החזיק", "אסר"]
def paragraph6 : List String := ["אמר", "רב", "פפא", "אימא", "אע\"פ", "שהחזיק", "והא", "אע\"פ", "שלא", "החזיק", "קתני", "ה\"ק", "אע\"פ", "שהחזיק", "משחשיכה", "כיון", "דלא", "הוה", "ליה", "להחזיק", "מבעוד", "יום", "אינו", "אוסר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev prohibits (diedByDay tookPossession : Bool) : Bool := diedByDay

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 38).take 4 = ["פפא", "אימא", "אע\"פ", "שהחזיק"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 6 = ["כיון", "דהוה", "ליה", "להחזיק", "מבעוד", "יום"]) ∧
    (prohibits true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 51).take 9 = ["כיון", "דלא", "הוה", "ליה", "להחזיק", "מבעוד", "יום", "אינו", "אוסר"]) ∧
    (prohibits false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ConvertsPropertyBeforeNightfall
