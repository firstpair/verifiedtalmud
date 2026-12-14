import VerifiedTalmud.Catalog
/-! 10b:22–24. Rav and Shmuel disagree. The flags mark that no fly crossed his table, that his linen sheet stayed clean, and which of the two views is taken. The first flag marks the master and the second the servant. He is holy, but his servant Gehazi is not. -/
namespace Talmud.HowSheKnewHeWasHoly
open Catalog

def paragraph22 : List String := ["(מלכים", "ב", "ד,", "ט)", "ותאמר", "אל", "אישה", "הנה", "נא", "ידעתי", "כי", "איש", "אלהים", "קדוש", "הוא", "א\"ר", "יוסי", "בר'", "חנינא", "מכאן", "שהאשה", "מכרת", "באורחין", "יותר", "מן", "האיש"]
def paragraph23 : List String := ["קדוש", "הוא", "מנא", "ידעה", "רב", "ושמואל", "חד", "אמר", "שלא", "ראתה", "זבוב", "עובר", "על", "שולחנו", "וחד", "אמר", "סדין", "של", "פשתן", "הציעה", "על", "מטתו", "ולא", "ראתה", "קרי", "עליו"]
def paragraph24 : List String := ["קדוש", "הוא", "א\"ר", "יוסי", "בר'", "חנינא", "הוא", "קדוש", "ומשרתו", "אינו", "קדוש", "(שנא')", "(מלכים", "ב", "ד,", "כז)", "ויגש", "גיחזי", "להדפה", "א\"ר", "יוסי", "בר'", "חנינא", "שאחזה", "בהוד", "יפיה."]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev knewHoly (noFly cleanSheet firstView : Bool) := if firstView then noFly else cleanSheet
abbrev holy (isMaster isServant : Bool) := isMaster && !isServant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 16).take 4 = ["יוסי", "בר'", "חנינא", "מכאן"]) else
  if p = «rav» then decide ((words.drop 30).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 2 = ["ושמואל", "חד"]) else
  if p = «gechazi» then decide ((words.drop 68).take 2 = ["ויגש", "גיחזי"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 34).take 6 = ["שלא", "ראתה", "זבוב", "עובר", "על", "שולחנו"]) ∧
    (knewHoly f c true = f ∧ knewHoly f c false = c) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 58).take 5 = ["הוא", "קדוש", "ומשרתו", "אינו", "קדוש"]) ∧
    (holy true false = true ∧ holy m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HowSheKnewHeWasHoly
