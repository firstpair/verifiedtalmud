import VerifiedTalmud.Catalog
/-! 27a:21–22. The flags record that the informant had heard Rav Sheshet and that Abaye asked him. Abaye’s advice presumes that one who frequents the Sages will have heard an explanation. The model keeps that as a separate premise. -/
namespace Talmud.AskingFrequentScholar
open Catalog

def paragraph21 : List String := ["א\"ל", "אביי", "לההוא", "מרבנן", "דהוה", "מסדר", "מתניתא", "קמיה", "דרב", "ששת", "מי", "שמיע", "לך", "מרב", "ששת", "מאי", "דוכסוסיא", "אמר", "ליה", "הכי", "אמר", "רב", "ששת", "פרשא", "דמתא"]
def paragraph22 : List String := ["אמר", "אביי", "הלכך", "האי", "צורבא", "מרבנן", "דשמע", "ליה", "מילתא", "ולא", "ידע", "פירושא", "לישיילה", "קמיה", "דשכיח", "קמיה", "רבנן", "דלא", "אפשר", "דלא", "שמיע", "ליה", "מן", "גברא", "רבה"]

def words : List String := paragraph21 ++ paragraph22
abbrev learns (heard asked : Bool) := heard && asked

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 1 = ["ששת"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 7 = ["מי", "שמיע", "לך", "מרב", "ששת", "מאי", "דוכסוסיא"] ∧
     (words.drop 23).take 2 = ["פרשא", "דמתא"]) ∧
    (learns h a = true ↔ h = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 37).take 5 = ["לישיילה", "קמיה", "דשכיח", "קמיה", "רבנן"]) ∧
    (learns false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AskingFrequentScholar
