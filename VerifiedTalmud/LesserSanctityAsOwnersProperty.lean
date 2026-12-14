import VerifiedTalmud.Catalog
/-! 114a:2–3. A person cannot prohibit what is not his own, so only offerings of lesser sanctity, which Rabbi Yosei HaGelili deems the owner’s property, can be set aside for or used in idol worship. The flags mark lesser sanctity and Rabbi Yosei HaGelili’s view. “And commits a trespass against the Lord” includes offerings of lesser sanctity as the owner’s property; offerings of greater sanctity are never his. -/
namespace Talmud.LesserSanctityAsOwnersProperty
open Catalog

def paragraph2 : List String := ["אלא", "מוקצה", "ונעבד", "אין", "אדם", "אוסר", "דבר", "שאינו", "שלו", "בקדשים", "קלים", "ואליבא", "דר'", "יוסי", "הגלילי", "דאמר", "קדשים", "קלים", "ממון", "בעלים", "הוא"]
def paragraph3 : List String := ["דתניא", "(ויקרא", "ה,", "כא)", "ומעלה", "מעל", "בה'", "לרבות", "קדשים", "קלים", "שהן", "ממונו", "דברי", "רבי", "יוסי", "הגלילי"]

def words : List String := paragraph2 ++ paragraph3
abbrev ownersProperty (lesserSanctity yoseHaGelili : Bool) : Bool := lesserSanctity && yoseHaGelili

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 34).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 6 = ["אין", "אדם", "אוסר", "דבר", "שאינו", "שלו"]) ∧
    (ownersProperty false y = false ∧ ownersProperty true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (l y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 28).take 5 = ["לרבות", "קדשים", "קלים", "שהן", "ממונו"]) ∧
    (ownersProperty l y = true ↔ l = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases y <;> decide

end Talmud.LesserSanctityAsOwnersProperty
