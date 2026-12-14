import VerifiedTalmud.Catalog
/-! 76a:2–3. An eiruv placed in a gatehouse, portico or balcony is no eiruv; flags: treated as a gatehouse, carried into a house not joined. Then he carries through a house not joined with him, so neither acquires the eiruv either way. -/
namespace Talmud.TwoHousesBetweenTwoCourtyards
open Catalog

def paragraph2 : List String := ["בדיק", "להו", "רחבה", "לרבנן", "ב'", "חצרות", "וב'", "בתים", "ביניהם", "זה", "בא", "דרך", "זה", "ונתן", "עירובו", "בזה", "וזה", "בא", "דרך", "זה", "ונתן", "עירובו", "בזה", "קנו", "עירוב", "או", "לא", "מי", "משוי'", "להו", "לגבי", "דהאי", "בית", "ולגבי", "דהאי", "בית", "שער", "[ולגבי", "דהאי", "בית", "שער", "ולגבי", "דהאי", "בית]"]
def paragraph3 : List String := ["אמרו", "ליה", "שניהן", "לא", "קנו", "עירוב", "מה", "נפשך", "אי", "בית", "שער", "משוית", "ליה", "הנותן", "את", "עירובו", "בבית", "שער", "אכסדרה", "ומרפסת", "אינו", "עירוב", "אי", "בית", "משוית", "ליה", "קא", "מטלטל", "לבית", "דלא", "מערב", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev acquires (asGatehouse carriesToUnjoined : Bool) : Bool := !asGatehouse && !carriesToUnjoined

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 0).take 3 = ["בדיק", "להו", "רחבה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rahava» = true ∧
     (words.drop 57).take 9 = ["הנותן", "את", "עירובו", "בבית", "שער", "אכסדרה", "ומרפסת", "אינו", "עירוב"]) ∧
    (acquires true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    (inPassage «rahava» = true ∧
     (words.drop 70).take 6 = ["קא", "מטלטל", "לבית", "דלא", "מערב", "ליה"]) ∧
    (acquires g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoHousesBetweenTwoCourtyards
