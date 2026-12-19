import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 59b:5. The objection is reported as Rav Ashi to Rav Kahana or Rav Huna son of Rav Natan to Rav Pappa. The answer treats the specific impossibility here like loss or impurity of the sacrificial portions. For the breast and thigh assigned to Aaron and his sons, the cited baraita preserves the share despite loss or impurity. Here disable the separate exceptional obstacle. -/
namespace Talmud.UnavailableAltarPortions
open Catalog

def words : List String := ["אמר", "ליה", "כיון", "דלא", "אפשר", "עשאום", "כמי", "שנטמאו", "או", "שאבדו", "דתניא", "יכול", "נטמאו", "אמורין", "או", "שאבדו", "לא", "יהו", "כהנים", "זכאין", "בחזה", "ושוק", "תלמוד", "לומר", "(ויקרא", "ז,", "לא)", "והיה", "החזה", "לאהרן", "ולבניו", "מכל", "מקום"]

def context59bp3 : List String := ["אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "ואמרי", "לה", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "והא", "כמה", "דלא", "מתקטרי", "אמורין", "כהנים", "לא", "מצו", "אכלי", "בשר", "דתניא", "יכול", "יהו", "כהנים", "רשאין", "בחזה", "ושוק", "קודם", "הקטרת", "אמורין", "תלמוד", "לומר", "(ויקרא", "ז,", "לא)", "והקטיר", "הכהן", "את", "החלב", "המזבחה", "והדר", "(ויקרא", "ז,", "לא)", "והיה", "החזה", "לאהרן", "ולבניו"]
def context59bp5 : List String := ["אמר", "ליה", "כיון", "דלא", "אפשר", "עשאום", "כמי", "שנטמאו", "או", "שאבדו", "דתניא", "יכול", "נטמאו", "אמורין", "או", "שאבדו", "לא", "יהו", "כהנים", "זכאין", "בחזה", "ושוק", "תלמוד", "לומר", "(ויקרא", "ז,", "לא)", "והיה", "החזה", "לאהרן", "ולבניו", "מכל", "מקום"]
def allotted (burned impure lost blocked : Bool) :=
  burned || impure || lost || blocked
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context59bp3.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context59bp3.drop 4).take 2 = ["לרב", "כהנא"]) else
  if p = «rav-huna-b-rav-natan» then decide ((context59bp3.drop 8).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-pappa» then decide ((context59bp3.drop 13).take 2 = ["לרב", "פפא"]) else
  if p = «aaron» then decide ((context59bp5.drop 29).take 2 = ["לאהרן", "ולבניו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 8 = ["כיון", "דלא", "אפשר", "עשאום", "כמי", "שנטמאו", "או", "שאבדו"]) ∧
    (allotted b false false true = allotted b true false false ∧ allotted b false false true = allotted b false true false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (i l : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 11).take 5 = ["יכול", "נטמאו", "אמורין", "או", "שאבדו"] ∧
     (words.drop 27).take 6 = ["והיה", "החזה", "לאהרן", "ולבניו", "מכל", "מקום"]) ∧
    (allotted false i l false = true ↔ i = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

end Talmud.UnavailableAltarPortions
