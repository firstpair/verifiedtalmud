import VerifiedTalmud.Catalog
/-! 20a:9–10. Within the discussion of refreshed memory, separate unaided recall from a successful reminder by the party or another witness. Hold all other qualifications fixed. Contrast the reminder by a fellow witness with a reminder by the interested party. The witness must actually remember. -/
namespace Talmud.WitnessPromptSource
open Catalog

def paragraph9 : List String := ["ת\"ר", "כותב", "אדם", "עדותו", "על", "השטר", "ומעיד", "עליה", "אפילו", "לאחר", "כמה", "שנים", "אמר", "רב", "הונא", "והוא", "שזוכרה", "מעצמו", "רבי", "יוחנן", "אמר", "אע\"פ", "שאין", "זוכרה", "מעצמו", "אמר", "רבה", "ש\"מ", "מדרבי", "יוחנן", "הני", "בי", "תרי", "דידעי", "סהדותא", "ומנשי", "חד", "מנייהו", "מדכר", "חד", "לחבריה"]
def paragraph10 : List String := ["איבעיא", "להו", "עצמו", "מאי", "רב", "חביבא", "אמר", "אפילו", "עצמו", "מר", "בריה", "דרב", "אשי", "אמר", "עצמו", "לא", "והלכתא", "עצמו", "לא"]

def words : List String := paragraph9 ++ paragraph10
abbrev qualifies (p : Person) (own recalled party : Bool) := own || (recalled && (!party || decide (p = «rav-haviva»)))

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 14).take 1 = ["הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 26).take 1 = ["רבה"]) else
  if p = «rav-haviva» then decide ((words.drop 46).take 1 = ["חביבא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 50).take 1 = ["מר"]) else
  false

theorem textualCase (o r p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-haviva» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 45).take 5 = ["רב", "חביבא", "אמר", "אפילו", "עצמו"] ∧
     (words.drop 50).take 7 = ["מר", "בריה", "דרב", "אשי", "אמר", "עצמו", "לא"]) ∧
    (qualifies «rav-haviva» o r p ≠ qualifies «mar-b-rav-ashi» o r p ↔ o = false ∧ r = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> cases p <;> decide

theorem consequence (o r : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-haviva» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 38).take 3 = ["מדכר", "חד", "לחבריה"] ∧
     (words.drop 57).take 3 = ["והלכתא", "עצמו", "לא"]) ∧
    (qualifies «mar-b-rav-ashi» o r false ≠ qualifies «mar-b-rav-ashi» o r true ↔ o = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.WitnessPromptSource
