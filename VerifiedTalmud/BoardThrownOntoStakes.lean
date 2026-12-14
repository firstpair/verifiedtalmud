import VerifiedTalmud.Catalog
/-! 99b:12–14. The flags mark the object coming to rest and the partition being formed. When both happen at once the case is Rabbi Yoḥanan’s dilemma. The flags mark landing on water and being the same kind. Water on water counts as coming to rest; a nut on water raises the question that follows. -/
namespace Talmud.BoardThrownOntoStakes
open Catalog

def paragraph12 : List String := ["בעי", "רבא", "זרק", "דף", "ונח", "על", "גבי", "יתידות", "מהו", "מאי", "קמיבעיא", "ליה", "הנחת", "חפץ", "ועשיית", "מחיצה", "בהדי", "הדדי", "קאתו", "היינו", "דרבי", "יוחנן"]
def paragraph13 : List String := ["כי", "קמיבעיא", "ליה", "לרבא", "כגון", "דזרק", "דף", "וחפץ", "על", "גביו", "מאי", "כיון", "דבהדי", "הדדי", "קאתו", "כהנחת", "חפץ", "ועשיית", "מחיצה", "דמי", "או", "דילמא", "כיון", "דלא", "אפשר", "דלא", "מידלא", "פורתא", "והדר", "נייח", "כעשיית", "מחיצה", "והנחת", "חפץ", "דמי", "תיקו"]
def paragraph14 : List String := ["אמר", "רבא", "פשיטא", "לי", "מים", "על", "גבי", "מים", "היינו", "הנחתן", "אגוז", "על", "גבי", "מים"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev simultaneous (placingObject makingPartition : Bool) := placingObject && makingPartition
abbrev restsThere (onWater sameKind : Bool) := onWater && sameKind

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["בעי", "רבא", "זרק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 3 = ["היינו", "דרבי", "יוחנן"]) else
  false

theorem textualCase (p m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 10 = ["הנחת", "חפץ", "ועשיית", "מחיצה", "בהדי", "הדדי", "קאתו", "היינו", "דרבי", "יוחנן"]) ∧
    (simultaneous p m = true ↔ p = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 6 = ["מים", "על", "גבי", "מים", "היינו", "הנחתן"]) ∧
    (restsThere true true = true ∧ (restsThere true k = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BoardThrownOntoStakes
