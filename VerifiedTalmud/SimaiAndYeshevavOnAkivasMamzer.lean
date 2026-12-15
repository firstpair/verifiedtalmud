import VerifiedTalmud.Catalog
/-! 64a:7–8. The flags mark that the union is forbidden and that it is a widow with a High Priest. Rabbi Akiva makes a mamzer from every forbidden union except that one. The flags mark that the union is forbidden and that no marriage can take hold between them in Israel. With both, the child is a mamzer. -/
namespace Talmud.SimaiAndYeshevavOnAkivasMamzer
open Catalog

def paragraph7 : List String := ["הרי", "בידו", "להשיאה", "אלמנה", "לכהן", "גדול", "וכר'", "סימאי", "דתניא", "ר'", "סימאי", "אומר", "מן", "הכל", "עושה", "ר'", "עקיבא", "ממזר", "חוץ", "מאלמנה", "לכהן", "גדול", "שהרי", "אמרה", "תורה", "(ויקרא", "כא,", "ז)", "לא", "יקח", "(ויקרא", "כא,", "ו)", "ולא", "יחלל", "חלולים", "עושה", "ואין", "עושה", "ממזרים"]
def paragraph8 : List String := ["כר'", "ישבב", "דאמר", "בואו", "ונצווח", "על", "עקיבא", "בן", "יוסף", "שהיה", "אומר", "כל", "שאין", "לו", "ביאה", "בישראל", "הולד", "ממזר"]

def words : List String := paragraph7 ++ paragraph8
abbrev akivaMamzer (forbiddenUnion widowToHighPriest : Bool) : Bool := forbiddenUnion && !widowToHighPriest
abbrev yeshevavMamzer (forbiddenUnion noMarriageTakesHold : Bool) : Bool := forbiddenUnion && noMarriageTakesHold

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((words.drop 7).take 1 = ["סימאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 16).take 1 = ["עקיבא"]) else
  if p = «rabbi-yeshevav» then decide ((words.drop 41).take 1 = ["ישבב"]) else
  false

theorem textualCase (f w : Bool) :
    (inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yeshevav» = true ∧
     (words.drop 12).take 3 = ["מן", "הכל", "עושה"]) ∧
    (akivaMamzer f w = true ↔ f = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (f n : Bool) :
    (inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yeshevav» = true ∧
     (words.drop 51).take 7 = ["כל", "שאין", "לו", "ביאה", "בישראל", "הולד", "ממזר"]) ∧
    (yeshevavMamzer f n = true ↔ f = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

end Talmud.SimaiAndYeshevavOnAkivasMamzer
