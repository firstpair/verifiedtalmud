import VerifiedTalmud.Catalog
/-! 32b:6, 32b:7–8, 32b:9, 32b:10. Use Rabbi Yehuda HaNasi’s derivation in the comparison. Require separate textual inclusion for misuse even with the high sanctity designation. In the response to the objection to Ulla, take the restriction as rabbinic and the slaughter as otherwise valid. Permission depends on redemption while effect survives the breach. Count one underlying exposure. The reply reads two as potential on the hypothesis that the second consecration too had Torah force. Restrict the burial comparison to deaths before redemption and represent the alternative of redemption as removal from the burial rule. -/
namespace Talmud.ASecondPotentialMisuse
open Catalog

def paragraph6 : List String := ["למה", "לי", "קרא", "קדשי", "קדשים", "כתיב", "בהו", "אלא", "אע\"ג", "דקדשי", "קדשים", "כתיב", "בהו", "בעי", "קרא", "לרביינהו", "למעילה", "חרמים", "נמי", "אע\"ג", "דקדשי", "קדשים", "כתיב", "בהו", "בעי", "קרא", "לרבויינהו", "למעילה"]
def paragraph7 : List String := ["גופא", "המקדיש", "עולה", "לבד\"ה", "אין", "בה", "אלא", "עיכוב", "גיזברין", "בלבד", "מיתיבי", "המקדיש", "עולה", "לבד\"ה", "אסור", "לשוחטה", "עד", "שתפדה"]
def paragraph8 : List String := ["מדרבנן", "ה\"נ", "מסתברא", "מדקתני", "סיפא", "אם", "עבר", "ושחטה", "מה", "שעשה", "עשוי"]
def paragraph9 : List String := ["אלא", "מאי", "מדרבנן", "אי", "הכי", "אימא", "סיפא", "ומועלין", "שתי", "מעילות", "ואי", "(מעילה)", "מדרבנן", "אמאי", "שתי", "מעילות", "הכי", "קאמר", "וראויה", "למעול", "בה", "שתי", "מעילות"]
def paragraph10 : List String := ["ואם", "מתו", "יקברו", "כו'"]
def context32ap12 : List String := ["ומי", "אמר", "עולא", "הכי", "והא", "אמר", "עולא", "המתפיס", "עולה", "לבד\"ה", "אין", "בה", "אלא", "עיכוב"]
def context32bp5 : List String := ["דתניא", "רבי", "אומר", "(ויקרא", "ג,", "טז)", "כל", "חלב", "לה'", "לרבות", "אימורי", "קדשים", "קלים", "למעילה"]
def context32ap1 : List String := ["מתני׳", "אחד", "קדשי", "מזבח", "ואחד", "קדשי", "בדק", "הבית", "אין", "משנין", "אותן", "מקדושה", "לקדושה", "ומקדישין", "אותן", "הקדש", "עילוי", "ומחרימין", "אותן", "ואם", "מתו", "יקברו", "רבי", "שמעון", "אומר", "קדשי", "בדק", "הבית", "אם", "מתו", "יפדו"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def counts (secondByTorah : Bool) : Nat := if secondByTorah then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context32ap12.drop 1).take 2 = ["אמר", "עולא"]) else
  if p = «rabi» then decide ((context32bp5.drop 0).take 2 = ["דתניא", "רבי"]) else
  if p = «shimon-bar-yochai» then decide ((context32ap1.drop 22).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem additionalText (label cited : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 9 = ["חרמים", "נמי", "אע\"ג", "דקדשי", "קדשים", "כתיב", "בהו", "בעי", "קרא"]) ∧
    ((label && cited) ≠ label ↔ label = true ∧ cited = false) := by
  refine ⟨by decide, ?_⟩
  cases label <;> cases cited <;> decide

theorem validAfterTheFact (redeemed sound : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 42).take 4 = ["אסור", "לשוחטה", "עד", "שתפדה"] ∧
     (words.drop 51).take 6 = ["אם", "עבר", "ושחטה", "מה", "שעשה", "עשוי"]) ∧
    ((redeemed && sound) ≠ sound ↔ redeemed = false ∧ sound = true) := by
  refine ⟨by decide, ?_⟩
  cases redeemed <;> cases sound <;> decide

theorem counterfactualCount (x : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 75).take 5 = ["וראויה", "למעול", "בה", "שתי", "מעילות"]) ∧
    (counts x - counts false = 1 ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem deathBeforeRedemption (maintenance : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context32ap1.drop 25).take 6 = ["קדשי", "בדק", "הבית", "אם", "מתו", "יפדו"] ∧
     (words.drop 80).take 3 = ["ואם", "מתו", "יקברו"]) ∧
    ((!maintenance) ≠ true ↔ maintenance = true) := by
  refine ⟨by decide, ?_⟩
  cases maintenance <;> decide

end Talmud.ASecondPotentialMisuse
