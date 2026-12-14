import VerifiedTalmud.Catalog
/-! 62b:21. The flags record the word in the verse about the daughters of Zion and the similar word in the passage on skin afflictions. Both occurrences are required. The model does not assess the spelling difference the passage notes. -/
namespace Talmud.ScabVerbalLink
open Catalog

def words : List String := ["(ישעיהו", "ג,", "יז)", "(וספח)", "ה'", "קדקוד", "בנות", "ציון", "אמר", "רבי", "יוסי", "ברבי", "חנינא", "מלמד", "שפרחה", "בהן", "צרעת", "כתיב", "הכא", "ושפח", "וכתיב", "התם", "(ויקרא", "יד,", "נו)", "לשאת", "ולספחת"]

abbrev linked (here there : Bool) := here && there

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 13).take 4 = ["מלמד", "שפרחה", "בהן", "צרעת"]) ∧
    (linked true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h t : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 17).take 5 = ["כתיב", "הכא", "ושפח", "וכתיב", "התם"]) ∧
    (linked h t = true ↔ h = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.ScabVerbalLink
