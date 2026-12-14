import VerifiedTalmud.Catalog
/-! 59a:4–5. Record who applied a verse to whom. Shmuel had first warned Rav about a possible defect. Each of the two applies a verse to the other. -/
namespace Talmud.RavAndShmuelVerses
open Catalog

def paragraph4 : List String := ["ההוא", "בר", "טביא", "דאתא", "לבי", "ריש", "גלותא", "דהוה", "מפסק", "כרען", "בתרייתא", "בדקיה", "רב", "בצומת", "הגידין", "ואכשריה", "סבר", "למיכל", "מיניה", "באומצא", "א\"ל", "שמואל", "לא", "חייש", "מר", "לניקורי"]
def paragraph5 : List String := ["א\"ל", "מאי", "תקנתא", "נותביה", "בתנורא", "דאיהו", "בדיק", "נפשיה", "אותביה", "נפל", "תילחי", "תילחי", "קרי", "שמואל", "עליה", "דרב", "(משלי", "יב,", "כא)", "לא", "יאונה", "לצדיק", "כל", "און", "קרי", "רב", "עליה", "דשמואל", "(דניאל", "ד,", "ו)", "כל", "רז", "לא", "אנס", "לך:"]

def words : List String := paragraph4 ++ paragraph5
abbrev praised (p : Person) : Option Person := if p = «shmuel-(amora)» then some «rav» else if p = «rav» then some «shmuel-(amora)» else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 2 = ["בדקיה", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 4 = ["לא", "חייש", "מר", "לניקורי"] ∧
     (words.drop 38).take 4 = ["קרי", "שמואל", "עליה", "דרב"]) ∧
    (praised «shmuel-(amora)» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 50).take 4 = ["קרי", "רב", "עליה", "דשמואל"]) ∧
    (praised «rav» = some «shmuel-(amora)» ∧ praised «rav» ≠ praised «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAndShmuelVerses
