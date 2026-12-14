import VerifiedTalmud.Catalog
/-! 25b:24. The flags record that the sacred object is present, that it was taken out, and that it was placed in a container within a container. In the story the Torah scroll simply lay there, with neither remedy applied. -/
namespace Talmud.ScrollInBridalChamber
open Catalog

def words : List String := ["רב", "אחאי", "איעסק", "ליה", "לבריה", "בי", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "עייליה", "לחופה", "ולא", "הוה", "מסתייעא", "מילתא", "אזל", "בתריה", "לעיוני", "חזא", "ספר", "תורה", "דמנחא", "אמר", "להו", "איכו", "השתא", "לא", "אתאי", "סכנתון", "לברי", "דתניא", "בית", "שיש", "בו", "ספר", "תורה", "או", "תפילין", "אסור", "לשמש", "בו", "את", "המטה", "עד", "שיוציאם", "או", "שיניחם", "כלי", "בתוך", "כלי"]

abbrev permitted (present removed doubled : Bool) := !present || removed || doubled

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 1).take 1 = ["אחאי"]) else
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 7).take 5 = ["יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     (words.drop 46).take 7 = ["עד", "שיוציאם", "או", "שיניחם", "כלי", "בתוך", "כלי"]) ∧
    (permitted true r d = true ↔ r = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     (words.drop 21).take 4 = ["חזא", "ספר", "תורה", "דמנחא"]) ∧
    (permitted p false false = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ScrollInBridalChamber
