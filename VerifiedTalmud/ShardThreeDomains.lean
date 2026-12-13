import VerifiedTalmud.Catalog
/-! 124b:20–21. Number courtyard, karmelit and public domain from zero to two. The three reported upper bounds increase strictly. In the three-domain model with a usable shard, the public domain alone lies above both other thresholds and within Rava’s. -/
namespace Talmud.ShardThreeDomains
open Catalog

def paragraph20 : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "חרס", "קטנה", "מותר", "לטלטל", "בחצר", "אבל", "בכרמלית", "לא", "ורב", "נחמן", "דידיה", "אמר", "אפילו", "בכרמלית", "אבל", "ברה\"ר", "לא", "ורבא", "אמר", "אפילו", "ברה\"ר"]
def paragraph21 : List String := ["ואזדא", "רבא", "לטעמיה", "דרבא", "הוה", "קאזיל", "בריתקא", "דמחוזא", "אתווסאי", "מסאניה", "טינא", "אתא", "שמעיה", "שקל", "חספא", "וקא", "מכפר", "ליה", "רמו", "ביה", "רבנן", "קלא", "אמר", "לא", "מיסתייא", "דלא", "גמירי", "מיגמר", "נמי", "מגמרי", "אילו", "בחצר", "הואי", "מי", "לא", "הוה", "חזיא", "לכסויי", "ביה", "מנא", "הכא", "נמי", "חזיא", "לדידי"]

def words : List String := paragraph20 ++ paragraph21
def places (p : Person) := if p = «shmuel-(amora)» then 0 else if p = «rav-nachman-b-yaakov» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["בחצר", "אבל", "בכרמלית", "לא"] ∧
     (words.drop 17).take 5 = ["אפילו", "בכרמלית", "אבל", "ברה\"ר", "לא"] ∧
     (words.drop 24).take 2 = ["אפילו", "ברה\"ר"]) ∧
    (places «shmuel-(amora)» < places «rav-nachman-b-yaakov» ∧ places «rav-nachman-b-yaakov» < places «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 3 = ["ואזדא", "רבא", "לטעמיה"] ∧
     (words.drop 66).take 4 = ["הכא", "נמי", "חזיא", "לדידי"]) ∧
    ((places «shmuel-(amora)» < d ∧ places «rav-nachman-b-yaakov» < d ∧ d ≤ places «rava») ↔ d = 2) := by
  refine ⟨by decide, ?_⟩
  change (0 < d ∧ 1 < d ∧ d ≤ 2) ↔ d = 2
  omega

end Talmud.ShardThreeDomains
