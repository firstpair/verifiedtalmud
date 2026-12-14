import VerifiedTalmud.Catalog
/-! 50a:4–6. Code 1 is the light, code 2 the laws of plagues and tents, code 3 people; Rabbi Elazar reads the verse as the light. Rav Yosef, son of Rabbi Yehoshua ben Levi, appears in the story that follows. Rabbi Yoḥanan reads it as the laws of plagues and tents, Rabbi Yehoshua ben Levi as people precious in this world. -/
namespace Talmud.PreciousAndHeavyInTheWorldToCome
open Catalog

def paragraph4 : List String := ["א\"ר", "אלעזר", "זה", "אור", "שיקר", "בעולם", "הזה", "וקפוי", "לעולם", "הבא"]
def paragraph5 : List String := ["ר'", "יוחנן", "אמר", "אלו", "נגעים", "ואהלות", "שיקרין", "הן", "בעוה\"ז", "וקפויין", "הן", "לעולם", "הבא"]
def paragraph6 : List String := ["ור'", "יהושע", "בן", "לוי", "אמר", "אלו", "בני", "אדם", "שיקרין", "הן", "בעולם", "הזה", "וקפויין", "הן", "לעוה\"ב", "כי", "הא", "דרב", "יוסף", "בריה", "דר'", "יהושע", "בן", "לוי", "חלש", "ואיתנגיד", "כי", "הדר", "אמר", "ליה", "אבוה", "מאי", "חזית", "אמר", "ליה", "עולם", "הפוך", "ראיתי", "עליונים", "למטה", "ותחתונים", "למעלה", "אמר", "לו", "בני", "עולם", "ברור", "ראית", "ואנן", "היכי", "התם", "כי", "היכי", "דאיתו", "אנן", "הכא", "הכי", "איתינן", "התם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def heavyThere (p : Person) (thing : Nat) : Bool := (decide (p = «rabbi-elazar-b-pedat») && thing == 1) || (decide (p = «rabbi-yochanan-b-napacha») && thing == 2) || (decide (p = «rabbi-yehoshua-b-levi») && thing == 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["אלעזר", "זה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["יוחנן", "אמר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 24).take 4 = ["יהושע", "בן", "לוי", "אמר"]) else
  if p = «rav-yosef-b-r-yehoshua» then decide ((words.drop 41).take 2 = ["יוסף", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yosef-b-r-yehoshua» = true ∧
     (words.drop 2).take 5 = ["זה", "אור", "שיקר", "בעולם", "הזה"]) ∧
    (heavyThere «rabbi-elazar-b-pedat» 1 = true ∧ heavyThere «rabbi-elazar-b-pedat» 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yosef-b-r-yehoshua» = true ∧
     (words.drop 13).take 3 = ["אלו", "נגעים", "ואהלות"]) ∧
    (heavyThere «rabbi-yochanan-b-napacha» 2 = true ∧ heavyThere «rabbi-yehoshua-b-levi» 3 = true ∧ heavyThere «rabbi-yehoshua-b-levi» 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PreciousAndHeavyInTheWorldToCome
