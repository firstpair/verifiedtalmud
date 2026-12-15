import VerifiedTalmud.Catalog
/-! 28b:6–8. Rabbi Meir counts successive gorings for a forewarned ox, but possession must resemble the ox: when one goring exists the other does not, and likewise when this fruit exists that fruit must not. The first flag is that the harvests come at separate times; the second that earlier fruit is still present. With the caper the fruit is already there and only finishes ripening day by day, so the harvests overlap and do not establish possession. -/
namespace Talmud.ThreeFruitsAndTheForewarnedOx
open Catalog

def paragraph6 : List String := ["ולר\"מ", "דאמר", "ריחק", "נגיחותיו", "חייב", "קירב", "נגיחותיו", "לא", "כ\"ש", "אכלה", "תלתא", "פירי", "בחד", "יומא", "כגון", "תאנה", "ליהוי", "חזקה"]
def paragraph7 : List String := ["דומיא", "דשור", "המועד", "מה", "שור", "המועד", "בעידנא", "דאית", "ליה", "הא", "נגיחה", "ליתא", "להא", "נגיחה", "הכא", "נמי", "בעידנא", "דאיתא", "להאי", "פירא", "ליתא", "להאי", "פירא"]
def paragraph8 : List String := ["אכלה", "תלתא", "פרי", "(בתלתא", "יומי)", "כגון", "צלף", "ליהוי", "חזקה", "התם", "פירא", "מיהא", "איתיה", "ומגמר", "הוא", "דקא", "גמר", "ואזיל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev establishesHolding (separateTimes fruitStillPresent : Bool) := separateTimes && !fruitStillPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ולר\"מ"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 7 = ["בעידנא", "דאיתא", "להאי", "פירא", "ליתא", "להאי", "פירא"]) ∧
    (establishesHolding true false = true ∧ establishesHolding false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 50).take 9 = ["התם", "פירא", "מיהא", "איתיה", "ומגמר", "הוא", "דקא", "גמר", "ואזיל"]) ∧
    (establishesHolding s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeFruitsAndTheForewarnedOx
