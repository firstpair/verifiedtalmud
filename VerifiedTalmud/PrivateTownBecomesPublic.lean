import VerifiedTalmud.Catalog
/-! 59a:8–10. Either the whole town or each alley by itself, never half of it. Yes, for any number of alleys; Rav Yehuda and Rav Naḥman only dispute which towns are examples. -/
namespace Talmud.PrivateTownBecomesPublic
open Catalog

def paragraph8 : List String := ["גמ׳", "היכי", "דמי", "עיר", "של", "יחיד", "ונעשית", "של", "רבים", "אמר", "רב", "יהודה", "כגון", "דאיסקרת'", "דריש", "גלותא"]
def paragraph9 : List String := ["א\"ל", "ר\"נ", "מ\"ט", "אילימא", "משום", "דשכיחי", "גבי", "הרמנא", "מדכרי", "אהדדי", "כולהו", "ישראל", "נמי", "בצפרא", "דשבתא", "שכיחי", "גבי", "הדדי", "אלא", "אמר", "רב", "נחמן", "כגון", "דיסקרתא", "דנתזואי"]
def paragraph10 : List String := ["ת\"ר", "עיר", "של", "יחיד", "ונעשית", "של", "רבים", "ורה\"ר", "עוברת", "בתוכה", "כיצד", "מערבין", "אותה", "עושה", "לחי", "מכאן", "ולחי", "מכאן", "או", "קורה", "מכאן", "וקורה", "מכאן", "ונושא", "ונותן", "באמצע", "ואין", "מערבין", "אותה", "לחצאין", "אלא", "או", "כולה", "או", "מבוי", "מבוי", "בפני", "עצמו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev allowed (alleys covered : Nat) : Bool := covered == alleys || covered == 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 4 = ["אמר", "רב", "יהודה", "כגון"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 4 = ["אלא", "אמר", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 67).take 12 = ["ואין", "מערבין", "אותה", "לחצאין", "אלא", "או", "כולה", "או", "מבוי", "מבוי", "בפני", "עצמו"]) ∧
    (allowed 10 5 = false ∧ allowed 10 10 = true ∧ allowed 10 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 54).take 5 = ["עושה", "לחי", "מכאן", "ולחי", "מכאן"]) ∧
    (allowed n n = true) := by
  refine ⟨by decide, ?_⟩
  simp [allowed]

end Talmud.PrivateTownBecomesPublic
