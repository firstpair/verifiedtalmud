import VerifiedTalmud.Catalog
/-! 29a:11–13. Rav Ḥama reports Rav Huna’s concession. With local precedent, the guarding difficulty and the yield advantage are alternative explanations for the gap. Test the continuity objection with day and night evidence separately. Abaye’s neighbors at 29a:14 can supply both. -/
namespace Talmud.InterruptedFieldsAndNightWitnesses
open Catalog

def paragraph11 : List String := ["פשיטא", "לא", "צריכא", "דאיכא", "דמובר", "ואיכא", "דלא", "מובר", "והאי", "גברא", "מוברה", "מהו", "דתימא", "א\"ל", "אם", "איתא", "דדידך", "הואי", "איבעי", "לך", "למיזרעה", "קמ\"ל", "דאמר", "ליה", "חדא", "ארעא", "בכוליה", "באגא", "לא", "מצינא", "לינטר"]
def paragraph12 : List String := ["ואי", "נמי", "בהכי", "ניחא", "לי", "דעבדא", "טפי"]
def paragraph13 : List String := ["תנן", "חזקת", "הבתים", "והא", "בתים", "דביממא", "ידעי", "בליליא", "לא", "ידעי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def context29ap10 : List String := ["אמר", "רב", "חמא", "ומודי", "רב", "הונא", "באתרי", "דמוברי", "באגי"]
def context29ap14 : List String := ["אמר", "אביי", "מאן", "מסהיד", "אבתים", "שיבבי", "שיבבי", "מידע", "ידעי", "ביממא", "ובליליא"]
def explainsGap (localPractice guarding yieldGain : Bool) :=
  localPractice && (guarding || yieldGain)
def attested (day night : Bool) := day && night
def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((context29ap10.drop 0).take 3 = ["אמר", "רב", "חמא"]) else
  if p = «rav-huna» then decide ((context29ap10.drop 4).take 2 = ["רב", "הונא"]) else
  if p = «abaye» then decide ((context29ap14.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (guard gain : Bool) :
    (inPassage «rav-hama» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 3).take 5 = ["דאיכא", "דמובר", "ואיכא", "דלא", "מובר"] ∧
     (words.drop 24).take 7 = ["חדא", "ארעא", "בכוליה", "באגא", "לא", "מצינא", "לינטר"] ∧
     (words.drop 33).take 5 = ["בהכי", "ניחא", "לי", "דעבדא", "טפי"]) ∧
    (explainsGap true guard gain = false ↔ guard = false ∧ gain = false) := by
  refine ⟨by decide, ?_⟩
  cases guard <;> cases gain <;> decide

theorem consequence (night : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 39).take 2 = ["חזקת", "הבתים"] ∧
     (words.drop 43).take 5 = ["דביממא", "ידעי", "בליליא", "לא", "ידעי"]) ∧
    (((context29ap14.drop 6).take 5 = ["שיבבי", "מידע", "ידעי", "ביממא", "ובליליא"]) ∧ (attested true night ≠ attested true false ↔ night = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases night <;> decide

end Talmud.InterruptedFieldsAndNightWitnesses
