import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:4–5. Paragraph 2 identifies Yose of Yokrat and the aligned translation supplies the father’s name here. The text pairs untimely fruit with the father’s words about his son’s untimely death. Distinguish the daughter in the second account from the son in the first. Both entries are relational. The attribution records the father’s response without endorsing his treatment of his children. -/
namespace Talmud.TheChildrenOfYoseOfYokrat
open Catalog

def paragraph4 : List String := ["אדהכי", "והכי", "אתא", "אבוה", "אמר", "להו", "לא", "תינקטו", "בדעתייכו", "דהאי", "דנגהנא", "אמצוה", "טרחנא", "ועד", "השתא", "הוא", "דסגאי", "אמרו", "ליה", "רחמנא", "לישבעך", "כי", "היכי", "דאשבען", "ברך", "אמר", "להו", "מהיכא", "אמרו", "הכי", "והכי", "הוה", "מעשה", "אמר", "לו", "בני", "אתה", "הטרחת", "את", "קונך", "להוציא", "תאנה", "פירותיה", "שלא", "בזמנה", "יאסף", "שלא", "בזמנו"]
def paragraph5 : List String := ["ברתיה", "מאי", "היא", "הויא", "ליה", "ברתא", "בעלת", "יופי", "יומא", "חד", "חזיא", "לההוא", "גברא", "דהויא", "כריא", "בהוצא", "וקא", "חזי", "לה", "אמר", "לו", "מאי", "האי", "אמר", "ליה", "רבי", "אם", "ללוקחה", "לא", "זכיתי", "לראותה", "לא", "אזכה", "אמר", "לה", "בתי", "קא", "מצערת", "להו", "לברייתא", "שובי", "לעפריך", "ואל", "יכשלו", "ביך", "בני", "אדם"]

def words : List String := paragraph4 ++ paragraph5
abbrev address1264 (second : Bool) := («rabbi-yose-from-yokrat», if second then «daughter-of-yose-of-yokrat» else «son-of-yose-of-yokrat»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-from-yokrat» then decide ((words.drop 3).take 1 = ["אבוה"]) else
  if p = «son-of-yose-of-yokrat» then decide ((words.drop 35).take 1 = ["בני"]) else
  if p = «daughter-of-yose-of-yokrat» then decide ((words.drop 83).take 1 = ["בתי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-from-yokrat» = true ∧
     inPassage «son-of-yose-of-yokrat» = true ∧
     inPassage «daughter-of-yose-of-yokrat» = true ∧
     (words.drop 2).take 2 = ["אתא", "אבוה"] ∧
     (words.drop 35).take 13 = ["בני", "אתה", "הטרחת", "את", "קונך", "להוציא", "תאנה", "פירותיה", "שלא", "בזמנה", "יאסף", "שלא", "בזמנו"]) ∧
    (address1264 false = («rabbi-yose-from-yokrat»,«son-of-yose-of-yokrat») ∧ «rabbi-yose-from-yokrat» ≠ «son-of-yose-of-yokrat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-from-yokrat» = true ∧
     inPassage «son-of-yose-of-yokrat» = true ∧
     inPassage «daughter-of-yose-of-yokrat» = true ∧
     (words.drop 48).take 3 = ["ברתיה", "מאי", "היא"] ∧
     (words.drop 81).take 3 = ["אמר", "לה", "בתי"]) ∧
    ((address1264 b).1 = (address1264 (!b)).1 ∧ (address1264 b).2 ≠ (address1264 (!b)).2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheChildrenOfYoseOfYokrat
