import VerifiedTalmud.Catalog
/-! 105b:6–7. The first flag marks a heavy man, the second that the others were already seated on the ground when Rebbi came in. Only both together leave him to pass over their heads. The first flag marks that he stepped over the heads of a holy people, the second that the attendant asked who he was. The attendant, called Avdan here, is not named: the catalog entry Rav Avdan is not clearly the same man. -/
namespace Talmud.StepsOverTheHeadsOfTheHolyPeople
open Catalog

def paragraph6 : List String := ["אדהכי", "אתא", "רבי", "למתיבתא", "אינהו", "דהוו", "קלילי", "יתיבו", "בדוכתייהו", "רבי", "ישמעאל", "ברבי", "יוסי", "אגב", "יוקריה", "הוה", "מפסע", "ואזיל"]
def paragraph7 : List String := ["אמר", "ליה", "אבדן", "מי", "הוא", "זה", "שמפסע", "על", "ראשי", "עם", "קדוש", "אמר", "ליה", "אני", "ישמעאל", "בר'", "יוסי", "שבאתי", "ללמוד", "תורה", "מרבי", "אמר", "ליה", "וכי", "אתה", "הגון", "ללמוד", "תורה", "מרבי"]

def words : List String := paragraph6 ++ paragraph7
abbrev stepsOverHeads (heavy othersSeated : Bool) : Bool := heavy && othersSeated
abbrev rebuked (stepsOver askedWhy : Bool) : Bool := stepsOver && askedWhy

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 3 = ["אתא", "רבי", "למתיבתא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 10).take 4 = ["ישמעאל", "ברבי", "יוסי", "אגב"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 4).take 5 = ["אינהו", "דהוו", "קלילי", "יתיבו", "בדוכתייהו"]) ∧
    (stepsOverHeads true true = true ∧ (stepsOverHeads h s = true → h = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 41).take 6 = ["וכי", "אתה", "הגון", "ללמוד", "תורה", "מרבי"]) ∧
    (rebuked true true = true ∧ (rebuked s a = true → s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.StepsOverTheHeadsOfTheHolyPeople
