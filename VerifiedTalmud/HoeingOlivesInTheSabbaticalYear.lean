import VerifiedTalmud.Catalog
/-! 44b:6–7. The flags mark renouncing the olives for the poor and paying for the hoeing. Since Aivu, Rav’s father, stood before him, he is taken to be the second Rabbi Elazar bar Tzadok. Aivu has no catalog entry. The first flag marks sealing cracks and the second strengthening the trees. Rav Ukva bar Ḥama is not linked: the catalog has a Mar Ukva bar Ḥama who may be the same man. -/
namespace Talmud.HoeingOlivesInTheSabbaticalYear
open Catalog

def paragraph6 : List String := ["אמר", "אייבו", "הוה", "קאימנא", "קמיה", "דרבי", "אלעזר", "בר", "צדוק", "אתא", "לקמיה", "ההוא", "גברא", "א\"ל", "קרייתא", "אית", "לי", "כרמיא", "אית", "לי", "זיתיא", "אית", "לי", "ואתו", "בני", "קרייתא", "ומקשקשין", "בכרמיא", "ואוכלין", "בזיתיא", "אריך", "או", "לא", "אריך", "א\"ל", "לא", "אריך", "הוה", "קא", "שביק", "ליה", "ואזיל", "אמר", "כדו", "הויתי", "דיירי", "בארעא", "הדא", "מ'", "שנין", "ולא", "חמיתי", "בר", "אינש", "מהלך", "בארחן", "דתקנן", "כדין", "הדר", "ואתי", "וא\"ל", "מאי", "מיעבד", "א\"ל", "אפקר", "זיתיא", "לחשוכיא", "ותן", "פריטיא", "לקשקושי", "כרמים"]
def paragraph7 : List String := ["וקשקושי", "מי", "שרי", "והא", "תניא", "(שמות", "כג,", "יא)", "והשביעית", "תשמטנה", "ונטשתה", "תשמטנה", "מלקשקש", "ונטשתה", "מלסקל", "אמר", "רב", "עוקבא", "בר", "חמא", "תרי", "קשקושי", "הוו", "חד", "סתומי", "פילי", "וחד", "אברויי", "אילני", "אברויי", "אילני", "אסור", "סתומי", "פילי", "שרי"]

def words : List String := paragraph6 ++ paragraph7
abbrev remedy (renounceOlives payForHoeing : Bool) := renounceOlives && payForHoeing
abbrev hoeingAllowed (sealsCracks improvesTrees : Bool) := sealsCracks && !improvesTrees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-tzadok-(ii)» then decide ((words.drop 5).take 5 = ["דרבי", "אלעזר", "בר", "צדוק", "אתא"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «rabbi-elazar-b-tzadok-(ii)» = true ∧
     (words.drop 64).take 6 = ["אפקר", "זיתיא", "לחשוכיא", "ותן", "פריטיא", "לקשקושי"]) ∧
    (remedy r p = true ↔ (r = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-tzadok-(ii)» = true ∧
     (words.drop 100).take 6 = ["אברויי", "אילני", "אסור", "סתומי", "פילי", "שרי"]) ∧
    (hoeingAllowed true false = true ∧ hoeingAllowed s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HoeingOlivesInTheSabbaticalYear
