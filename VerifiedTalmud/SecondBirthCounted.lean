import VerifiedTalmud.Catalog
/-! 10a:1–2. A true flag marks the question of the offering. For impurity and purity the second birth would then count. A true flag marks a stringent outcome. -/
namespace Talmud.SecondBirthCounted
open Catalog

def paragraph1 : List String := ["בטומאה", "מה", "לי", "א\"ר", "יהודה", "מי", "אמרינן", "עד", "כאן", "לא", "קא\"ל", "ר'", "יהודה", "ולד", "שני", "כמאן", "דליתיה", "דמי", "אלא", "לענין", "קרבן", "כיון", "דלא", "יצאה", "שעה", "שראויה", "להקריב", "בה", "קרבן", "הואיל", "וכן", "ולד", "שני", "כמאן", "דליתיה", "דמי", "אבל", "לענין", "טומאה", "וטהרה", "אימא", "סבירא", "ליה", "כמאן", "דאיתיה", "דמי", "ומפסקא", "טומאה", "דשני", "וממלא", "יומי", "טהרה", "דראשון", "והדר", "מונה", "יומי", "טהרה", "לשני"]
def paragraph2 : List String := ["או", "דלמא", "לרבי", "יהודה", "חומרא", "הוא", "דאית", "ליה", "אבל", "הכא", "קולא", "הוא", "וקולא", "לית", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev disregarded (forOffering : Bool) := forOffering
abbrev holds (stringency : Bool) := stringency

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 60).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 8 = ["ולד", "שני", "כמאן", "דליתיה", "דמי", "אלא", "לענין", "קרבן"]) ∧
    (disregarded o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 62).take 11 = ["חומרא", "הוא", "דאית", "ליה", "אבל", "הכא", "קולא", "הוא", "וקולא", "לית", "ליה"]) ∧
    (holds s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondBirthCounted
