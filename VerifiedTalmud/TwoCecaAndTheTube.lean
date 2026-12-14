import VerifiedTalmud.Catalog
/-! 58b:5–6. The first flag marks two ceca; the second marks ceca that empty into each other. The ruling follows Rav Huna, that an extra limb is like a missing one. The sage who ruled, Ravina, is not linked because several bear the name. The first flag marks a feature that all wild animals share; the second Rav Ashi’s first inclination. Rav Huna Mar bar Ḥiyya, who corrects him, has no catalog entry. -/
namespace Talmud.TwoCecaAndTheTube
open Catalog

def paragraph5 : List String := ["ההיא", "חיותא", "דהוה", "לה", "תרתי", "סניא", "דיבי", "אייתוה", "לרבינא", "וטרפה", "מדרב", "הונא", "ואי", "שפכן", "להדדי", "כשרה"]
def paragraph6 : List String := ["ההיא", "גובתא", "דהוה", "נפקא", "מבי", "כסי", "להובלילא", "סבר", "רב", "אשי", "למיטרפה", "א\"ל", "רב", "הונא", "מר", "בר", "חייא", "לרב", "אשי", "כל", "הני", "חיוי", "ברייתא", "הכי", "אית", "להו"]

def words : List String := paragraph5 ++ paragraph6
abbrev kosherCeca (twoCeca emptyIntoEachOther : Bool) : Bool := !twoCeca || emptyIntoEachOther
abbrev treifByTube (common ashiFirst : Bool) : Bool := ashiFirst && !common

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 10).take 2 = ["מדרב", "הונא"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 1 = ["אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 5 = ["דהוה", "לה", "תרתי", "סניא", "דיבי"] ∧
     (words.drop 12).take 4 = ["ואי", "שפכן", "להדדי", "כשרה"]) ∧
    (kosherCeca true e = e ∧ kosherCeca false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 4 = ["סבר", "רב", "אשי", "למיטרפה"] ∧
     (words.drop 35).take 7 = ["כל", "הני", "חיוי", "ברייתא", "הכי", "אית", "להו"]) ∧
    (treifByTube c true = !c ∧ treifByTube true a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.TwoCecaAndTheTube
