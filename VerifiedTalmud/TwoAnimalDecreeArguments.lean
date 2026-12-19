import VerifiedTalmud.Catalog
/-! 53b:7–10. The appearance of cooling and the owner’s travel limit are distinct arguments. -/
namespace Talmud.TwoAnimalDecreeArguments
open Catalog

def paragraph7 : List String := ["אי", "הכי", "אדם", "נמי", "אדם", "נראה", "כמיקר"]
def paragraph8 : List String := ["א\"ה", "בהמה", "נמי", "נראה", "כמיקר", "אין", "מיקר", "לבהמה"]
def paragraph9 : List String := ["ולבהמה", "מי", "גזרינן", "והתניא", "היתה", "עומדת", "חוץ", "לתחום", "קורא", "לה", "והיא", "באה", "ולא", "גזרינן", "דילמא", "אתי", "לאתויי"]
def paragraph10 : List String := ["אמר", "רבינא", "כגון", "שהיה", "תחום", "שלה", "מובלע", "בתוך", "תחום", "שלו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def ordinaryCooling (human : Bool) := human
def crossingConcern (outsideAnimal outsideOwner : Bool) := outsideAnimal && outsideOwner

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 32).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (human : Bool) :
    ((words.drop 4).take 3 = ["אדם", "נראה", "כמיקר"] ∧
     (words.drop 12).take 3 = ["אין", "מיקר", "לבהמה"]) ∧
    (ordinaryCooling human = false ↔ human = false) := by
  refine ⟨by decide, ?_⟩
  cases human <;> decide

theorem consequence (outsideAnimal : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 4 = ["קורא", "לה", "והיא", "באה"] ∧
     (words.drop 36).take 6 = ["תחום", "שלה", "מובלע", "בתוך", "תחום", "שלו"]) ∧
    (crossingConcern outsideAnimal false = false) := by
  refine ⟨by decide, ?_⟩
  cases outsideAnimal <;> decide

end Talmud.TwoAnimalDecreeArguments
