import VerifiedTalmud.Catalog
/-! 16a:7–9. The flags mark bloodshed (Joab’s house), an oath in vain (Naaman’s leprosy passing to Gehazi) and forbidden relations (Pharaoh). Each is listed among the seven sins punished with leprosy; a person with none of the three is not covered by these verses. Same flags. Pharaoh was afflicted over Sarai, so forbidden relations alone suffice to bring the affliction. -/
namespace Talmud.SinsThatBringLeprosy
open Catalog

def paragraph7 : List String := ["על", "שפיכות", "דמים", "דכתיב", "(שמואל", "ב", "ג,", "כט)", "ואל", "יכרת", "מבית", "יואב", "זב", "ומצורע", "וגו'"]
def paragraph8 : List String := ["ועל", "שבועת", "שוא", "דכתיב", "(מלכים", "ב", "ה,", "כג)", "ויאמר", "נעמן", "הואל", "קח", "ככרים", "וכתי'", "(מלכים", "ב", "ה,", "כז)", "וצרעת", "נעמן", "תדבק", "בך", "וגו'"]
def paragraph9 : List String := ["ועל", "גילוי", "עריות", "דכתיב", "(בראשית", "יב,", "יז)", "וינגע", "ה'", "את", "פרעה", "נגעים", "וגו'"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev leprosyFor (bloodshed vainOath forbiddenRelations : Bool) : Bool := bloodshed || vainOath || forbiddenRelations

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 11).take 1 = ["יואב"]) else
  if p = «naaman» then decide ((words.drop 24).take 1 = ["נעמן"]) else
  if p = «pharaoh» then decide ((words.drop 48).take 1 = ["פרעה"]) else
  false

theorem textualCase (b v r : Bool) :
    (inPassage «yoav» = true ∧
     inPassage «naaman» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 8).take 6 = ["ואל", "יכרת", "מבית", "יואב", "זב", "ומצורע"]) ∧
    (leprosyFor b v r = false ↔ b = false ∧ v = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> cases r <;> decide

theorem consequence (b v : Bool) :
    (inPassage «yoav» = true ∧
     inPassage «naaman» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 45).take 5 = ["וינגע", "ה'", "את", "פרעה", "נגעים"]) ∧
    (leprosyFor b v true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> decide

end Talmud.SinsThatBringLeprosy
