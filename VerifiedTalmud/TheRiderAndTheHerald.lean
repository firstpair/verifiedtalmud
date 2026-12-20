import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:10, 16a:11. Model Mordecai’s stated weakness from fasting as the obstacle and Haman’s stooping as the assistance. Rav Sheshet reads the later return as a return to sackcloth and fasting. With only these two men, taking Haman to be the rider makes the walking herald appear to be Mordecai. Recognizing the herald as her father fixes the rider uniquely. This tests the reported identifications. -/
namespace Talmud.TheRiderAndTheHerald
open Catalog

def paragraph10 : List String := ["בתר", "דשקלינהו", "למזייה", "לבשינהו", "למאניה", "אמר", "ליה", "סק", "ורכב", "אמר", "ליה", "לא", "יכילנא", "דכחישא", "חילאי", "מימי", "תעניתא", "גחין", "וסליק", "כי", "סליק", "בעט", "ביה", "אמר", "ליה", "לא", "כתיב", "לכו", "(משלי", "כד,", "יז)", "בנפל", "אויבך", "אל", "תשמח", "אמר", "ליה", "הני", "מילי", "בישראל", "אבל", "בדידכו", "כתיב", "(דברים", "לג,", "כט)", "ואתה", "על", "במותימו", "תדרוך"]
def paragraph11 : List String := ["(אסתר", "ו,", "יא)", "ויקרא", "לפניו", "ככה", "יעשה", "לאיש", "אשר", "המלך", "חפץ", "ביקרו", "כי", "הוה", "נקיט", "ואזיל", "בשבילא", "דבי", "המן", "חזיתיה", "ברתיה", "דקיימא", "אאיגרא", "סברה", "האי", "דרכיב", "אבוה", "והאי", "דמסגי", "קמיה", "מרדכי", "שקלה", "עציצא", "דבית", "הכסא", "ושדיתיה", "ארישא", "דאבוה", "דלי", "עיניה", "וחזת", "דאבוה", "הוא", "נפלה", "מאיגרא", "לארעא", "ומתה"]
def context16ap12 : List String := ["והיינו", "דכתיב", "וישב", "מרדכי", "אל", "שער", "המלך", "אמר", "רב", "ששת", "ששב", "לשקו", "ולתעניתו", "והמן", "נדחף", "אל", "ביתו", "אבל", "וחפוי", "ראש", "אבל", "על", "בתו", "וחפוי", "ראש", "על", "שאירע", "לו"]
def words : List String := paragraph10 ++ paragraph11

inductive Man where
  | haman | mordecai
  deriving DecidableEq
def herald : Man → Man
  | .haman => .mordecai
  | .mordecai => .haman
def mount (weakened helped : Bool) := !weakened || helped

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 67).take 2 = ["דבי", "המן"]) else
  if p = «mordekhai» then decide ((words.drop 79).take 2 = ["קמיה", "מרדכי"]) else
  if p = «daughter-of-haman-rooftop» then decide ((words.drop 69).take 2 = ["חזיתיה", "ברתיה"]) else
  if p = «rav-sheshet» then decide ((context16ap12.drop 7).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem mounting (f : Bool) :
    (inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (context16ap12.drop 10).take 3 = ["ששב", "לשקו", "ולתעניתו"] ∧
     (words.drop 11).take 6 = ["לא", "יכילנא", "דכחישא", "חילאי", "מימי", "תעניתא"] ∧
     (words.drop 17).take 2 = ["גחין", "וסליק"]) ∧
    (mount f true ≠ mount f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem mistake (rider : Man) :
    (inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «daughter-of-haman-rooftop» = true ∧
     (context16ap12.drop 20).take 8 = ["אבל", "על", "בתו", "וחפוי", "ראש", "על", "שאירע", "לו"] ∧
     (words.drop 73).take 8 = ["סברה", "האי", "דרכיב", "אבוה", "והאי", "דמסגי", "קמיה", "מרדכי"] ∧
     (words.drop 90).take 3 = ["וחזת", "דאבוה", "הוא"]) ∧
    (herald .haman = .mordecai ∧ (herald rider = .haman ↔ rider = .mordecai)) := by
  refine ⟨by decide, ?_⟩
  cases rider <;> decide

end Talmud.TheRiderAndTheHerald
