import VerifiedTalmud.Catalog
/-! 17b:8, 17b:15, 17b:16. Assume no neighboring pit. In the second account Abaye and Rava agree on unsuitable land. In the first account that land is precisely where they disagree. Keep the three handbreadths and plaster on each side of the boundary in the cited case. Together the two equal margins reach six without a further increase. The example continues on 18a with three handbreadths or plaster. Test the distance branch in the absence of plaster. -/
namespace Talmud.TheFirstExcavation
open Catalog

def paragraph8 : List String := ["תנן", "לא", "יחפור", "אדם", "בור", "סמוך", "לבורו", "של", "חבירו", "טעמא", "דאיכא", "בור", "הא", "ליכא", "בור", "סומך", "בשלמא", "להך", "לישנא", "דאמרת", "בשדה", "שאינה", "עשויה", "לבורות", "דברי", "הכל", "סומך", "מתניתין", "בשדה", "שאינה", "עשויה", "לבורות"]
def paragraph15 : List String := ["ודקארי", "לה", "מאי", "קארי", "לה", "בא", "בידים", "איצטריכא", "ליה", "ס\"ד", "אמינא", "כיון", "דבא", "בידים", "ליבעי", "נמי", "רווחא", "טפי", "קא", "משמע", "לן"]
def paragraph16 : List String := ["תא", "שמע", "מרחיקין", "את", "הגפת", "ואת", "הזבל", "ואת"]
def context17bp6 : List String := ["איכא", "דאמרי", "בשדה", "שאינה", "עשויה", "לבורות", "דברי", "הכל", "סומך", "כי", "פליגי", "בשדה", "העשויה", "לבורות", "אביי", "אמר", "סומך", "אפילו", "לרבנן", "דאמרי", "מרחיקין", "את", "האילן", "מן", "הבור", "עשרים", "וחמש", "אמה", "התם", "הוא", "דבעידנא", "דקא", "נטע", "איתא", "לבור", "אבל", "הכא", "בעידנא", "דקא", "חפר", "ליתא", "לבור"]
def context17bp7 : List String := ["ורבא", "אמר", "אינו", "סומך", "ואפילו", "לרבי", "יוסי", "דאמר", "זה", "חופר", "בתוך", "שלו", "וזה", "נוטע", "בתוך", "שלו", "הני", "מילי", "התם", "דבעידנא", "דקא", "נטע", "ליתנהו", "לשרשיו", "דמזקי", "לה", "לבור", "אבל", "הכא", "אמר", "ליה", "כל", "מרא", "ומרא", "דקא", "מחיית", "קא", "מרפית", "לה", "לארעאי"]
def context17bp14 : List String := ["תא", "שמע", "סלע", "הבא", "בידים", "זה", "חופר", "בורו", "מכאן", "וזה", "חופר", "בורו", "מכאן", "זה", "מרחיק", "שלשה", "טפחים", "וסד", "בסיד", "וזה", "מרחיק", "שלשה", "טפחים", "וסד", "בסיד", "בא", "בידים", "שאני"]
def context18ap1 : List String := ["המלח", "ואת", "הסיד", "ואת", "הסלעים", "מכותלו", "של", "חבירו", "ג'", "טפחים", "או", "סד", "בסיד", "טעמא", "דאיכא", "כותל", "הא", "ליכא", "כותל", "סומך"]
def words : List String := paragraph8 ++ paragraph15 ++ paragraph16

def mayDig (second suitable abaye : Bool) := if second then !suitable || abaye else !suitable && abaye
def protectedWall (distance : Nat) (plastered : Bool) := decide (3 ≤ distance) || plastered

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context17bp6.drop 14).take 3 = ["אביי", "אמר", "סומך"]) else
  if p = «rava» then decide ((context17bp7.drop 0).take 4 = ["ורבא", "אמר", "אינו", "סומך"]) else
  false

theorem readings (view : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 7 = ["טעמא", "דאיכא", "בור", "הא", "ליכא", "בור", "סומך"] ∧
     (words.drop 20).take 7 = ["בשדה", "שאינה", "עשויה", "לבורות", "דברי", "הכל", "סומך"]) ∧
    (mayDig true false view = true ∧ mayDig false false view = view) := by
  refine ⟨by decide, ?_⟩
  cases view <;> decide

theorem rock (a b : Nat) :
    ((context17bp14.drop 13).take 6 = ["זה", "מרחיק", "שלשה", "טפחים", "וסד", "בסיד"] ∧
     (words.drop 37).take 4 = ["בא", "בידים", "איצטריכא", "ליה"] ∧
     (words.drop 46).take 4 = ["ליבעי", "נמי", "רווחא", "טפי"]) ∧
    (a = 3 → b = 3 → a+b = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem materials (n : Nat) :
    ((context18ap1.drop 5).take 8 = ["מכותלו", "של", "חבירו", "ג'", "טפחים", "או", "סד", "בסיד"] ∧
     (words.drop 53).take 7 = ["תא", "שמע", "מרחיקין", "את", "הגפת", "ואת", "הזבל"]) ∧
    (protectedWall n false = true ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [protectedWall]

end Talmud.TheFirstExcavation
