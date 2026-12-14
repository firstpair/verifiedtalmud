import VerifiedTalmud.Catalog
/-! 66a:11–12. The flag records that a clot of blood fell from her after the fright. In Shmuel’s case nothing fell and he found no remedy. -/
namespace Talmud.FrightTestOutcomes
open Catalog

def paragraph11 : List String := ["ההיא", "דאתאי", "לקמיה", "דרבי", "אמר", "ליה", "לאבדן", "זיל", "בעתה", "אזל", "בעתה", "ונפל", "ממנה", "חררת", "דם", "אמר", "רבי", "נתרפאה", "זאת"]
def paragraph12 : List String := ["ההיא", "אתתא", "דאתאי", "לקמיה", "דמר", "שמואל", "אמר", "ליה", "לרב", "דימי", "בר", "יוסף", "זיל", "בעתה", "אזל", "בעתה", "ולא", "נפל", "ממנה", "ולא", "מידי", "אמר", "שמואל", "זו", "ממלאה", "ונופצת", "היא", "וכל", "הממלאה", "ונופצת", "אין", "לה", "תקנה"]

def words : List String := paragraph11 ++ paragraph12
abbrev cured (clotFell : Bool) := clotFell

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["לקמיה", "דרבי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 2 = ["דמר", "שמואל"]) else
  if p = «rav-dimi-b-yosef» then decide ((words.drop 28).take 3 = ["דימי", "בר", "יוסף"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-dimi-b-yosef» = true ∧
     (words.drop 11).take 8 = ["ונפל", "ממנה", "חררת", "דם", "אמר", "רבי", "נתרפאה", "זאת"]) ∧
    (cured c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-dimi-b-yosef» = true ∧
     (words.drop 35).take 5 = ["ולא", "נפל", "ממנה", "ולא", "מידי"] ∧
     (words.drop 49).take 3 = ["אין", "לה", "תקנה"]) ∧
    (cured a ≠ cured b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FrightTestOutcomes
