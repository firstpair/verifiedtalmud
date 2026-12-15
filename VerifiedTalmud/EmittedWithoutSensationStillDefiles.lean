import VerifiedTalmud.Catalog
/-! 43a:13–15. The first flag says the semen was dislodged with sensation, the second that it emerged with sensation; Rava asks about the case dislodged with sensation and emerged without. The first flag says it shoots like an arrow, the second that it emerged. Shmuel says it cannot fertilize but still defiles. -/
namespace Talmud.EmittedWithoutSensationStillDefiles
open Catalog

def paragraph13 : List String := ["מילתא", "דפשיטא", "ליה", "לשמואל", "מיבעיא", "ליה", "לרבא", "דבעי", "רבא", "נעקרה", "בהרגשה", "ויצתה", "שלא", "בהרגשה", "מהו"]
def paragraph14 : List String := ["ת\"ש", "בעל", "קרי", "שטבל", "ולא", "הטיל", "מים", "לכשיטיל", "מים", "טמא", "שאני", "התם", "דרובה", "בהרגשה", "נפק"]
def paragraph15 : List String := ["לישנא", "אחרינא", "אמרי", "לה", "אמר", "שמואל", "כל", "שכבת", "זרע", "שאינו", "יורה", "כחץ", "אינה", "מזרעת", "אזרועי", "הוא", "דלא", "מזרעא", "הא", "טמויי", "מטמיא", "שנאמר", "(דברים", "כג,", "יא)", "כי", "יהיה", "בך", "איש", "אשר", "לא", "יהיה", "טהור", "מקרה", "אפילו", "קרי", "בעולם"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev ravaAsks (p : Person) (uprootedFelt emergedFelt : Bool) : Bool := decide (p = «rava») && uprootedFelt && !emergedFelt
abbrev defilesFor (p : Person) (shootsLikeArrow emerged : Bool) : Bool := if p = «shmuel-(amora)» then emerged else shootsLikeArrow && emerged

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 8 = ["דבעי", "רבא", "נעקרה", "בהרגשה", "ויצתה", "שלא", "בהרגשה", "מהו"]) ∧
    (ravaAsks «rava» a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 44).take 7 = ["אזרועי", "הוא", "דלא", "מזרעא", "הא", "טמויי", "מטמיא"]) ∧
    (defilesFor «shmuel-(amora)» a b = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EmittedWithoutSensationStillDefiles
