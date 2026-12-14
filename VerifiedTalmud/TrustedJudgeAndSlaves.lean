import VerifiedTalmud.Catalog
/-! 128a:2–4. The flags record whether the halakha follows the Sages and whether the case is one of “I will give you.” The dispute concerns that case and the halakha follows the Sages, so he cannot retract; on Rabbi Meir’s view he could. The flags record whether the ruling follows Rabbi Abba and whether the claim is against slaves. Rabbi Abba treats slaves as land and lets creditors collect; Rav Naḥman does not. -/
namespace Talmud.TrustedJudgeAndSlaves
open Catalog

def paragraph2 : List String := ["מאי", "קא", "משמע", "לן", "תנינא", "אמר", "לו", "נאמן", "עלי", "אבא", "נאמן", "עלי", "אביך", "נאמנין", "עלי", "שלשה", "רועי", "בקר", "רבי", "מאיר", "אומר", "יכול", "לחזור", "בו", "וחכמים", "אומרים", "אינו", "יכול", "לחזור", "בו"]
def paragraph3 : List String := ["הא", "קא", "משמע", "לן", "דבאתן", "לך", "מחלוקת", "והלכה", "כדברי", "חכמים:"]
def paragraph4 : List String := ["שלח", "ליה", "רבי", "אבא", "לרב", "יוסף", "בר", "חמא", "הלכה", "גובין", "מן", "העבדים", "ורב", "נחמן", "אמר", "אין", "גובין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev retracts (rulesBySages promisedToGive : Bool) := !rulesBySages && promisedToGive
abbrev collects (abbaView fromSlaves : Bool) := !fromSlaves || abbaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-abba» then decide ((words.drop 42).take 2 = ["רבי", "אבא"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 44).take 4 = ["לרב", "יוסף", "בר", "חמא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 53).take 1 = ["נחמן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 12 = ["רבי", "מאיר", "אומר", "יכול", "לחזור", "בו", "וחכמים", "אומרים", "אינו", "יכול", "לחזור", "בו"]) ∧
    (retracts true p = false ∧ retracts false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 48).take 9 = ["הלכה", "גובין", "מן", "העבדים", "ורב", "נחמן", "אמר", "אין", "גובין"]) ∧
    (collects a true = a ∧ collects a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TrustedJudgeAndSlaves
