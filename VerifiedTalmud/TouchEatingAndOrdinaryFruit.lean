import VerifiedTalmud.Catalog
/-! 18b:10. After Rabbi Meir and the Rabbis have been used for the tithe contradiction, the initial proposal makes eating alone decisive for ordinary food, regardless of which food. Rav Shimi locates both ordinary cases in eating and invokes Rav Naḥman on fruit. Restrict food to bread and fruit. Only eating fruit separates the two tests, which continue to agree about touching. -/
namespace Talmud.TouchEatingAndOrdinaryFruit
open Catalog

def words : List String := ["לא", "קשיא", "כאן", "באכילה", "כאן", "בנגיעה"]
def context18bp9 : List String := ["דתנן", "כל", "הטעון", "ביאת", "מים", "מדברי", "סופרים", "מטמא", "את", "הקודש", "ופוסל", "את", "התרומה", "ומותר", "לחולין", "ולמעשר", "דברי", "רבי", "מאיר", "וחכמים", "אוסרים", "במעשר", "אלא", "חולין", "אחולין", "קשיא"]
def context18bp11 : List String := ["מתקיף", "לה", "רב", "שימי", "בר", "אשי", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "מאיר", "אלא", "באכילה", "דמעשר", "אבל", "בנגיעה", "דמעשר", "ובאכילה", "דחולין", "לא", "פליגי", "אלא", "אידי", "ואידי", "באכילה", "ולא", "קשיא", "כאן", "באכילה", "דנהמא", "כאן", "באכילה", "דפירי", "דאמר", "רב", "נחמן", "כל", "הנוטל", "ידיו", "לפירות", "הרי", "זה", "מגסי", "הרוח"]


def wash (eating bread refineFood : Bool) := eating && (!refineFood || bread)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context18bp9.drop 17).take 2 = ["רבי", "מאיר"]) else
  if p = «rav-shimi-b-ashi» then decide ((context18bp11.drop 2).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context18bp11.drop 37).take 2 = ["רב", "נחמן"]) else
  false

theorem proposal (bread : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 4 = ["כאן", "באכילה", "כאן", "בנגיעה"]) ∧
    (wash true bread false = true ∧ wash false bread false = false) := by
  refine ⟨by decide, ?_⟩
  cases bread <;> decide

theorem revision (eat bread : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["לא", "קשיא", "כאן", "באכילה"]) ∧
    ((wash eat bread false ≠ wash eat bread true ↔ eat = true ∧ bread = false)) := by
  refine ⟨by decide, ?_⟩
  cases eat <;> cases bread <;> decide

end Talmud.TouchEatingAndOrdinaryFruit
