import VerifiedTalmud.Catalog
/-! 14b:8. The examples pair each asset with a different defect, covering spoiled fruit, filmed wine and rusted coins. Fix two qualified traders. The owner may complete the panel as a qualified purchaser, just as a gentile may. Ownership itself confers no expertise. -/
namespace Talmud.AssessingDepreciatedSecondTithe
open Catalog

def words : List String := ["נטע", "רבעי", "ומעשר", "שני", "שאין", "דמיו", "ידועין", "בשלשה:", "תנו", "רבנן", "איזהו", "מעשר", "שני", "שאין", "דמיו", "ידועין", "פירות", "שהרקיבו", "ויין", "שהקרים", "ומעות", "שהחלידו", "תנו", "רבנן", "מעשר", "שני", "שאין", "דמיו", "ידועין", "פודין", "אותו", "בשלשה", "לקוחות", "אבל", "לא", "בשלשה", "שאין", "לקוחות", "אפילו", "נכרי", "אחד", "מהן", "אפילו", "אחד", "מהם", "בעלים"]

abbrev panel220 (a b c : Bool) := a && b && c
abbrev damaged220 := (words.drop 16).take 6

theorem textualCase  :
    ((words.drop 16).take 6 = ["פירות", "שהרקיבו", "ויין", "שהקרים", "ומעות", "שהחלידו"]) ∧
    (damaged220 = ["פירות","שהרקיבו","ויין","שהקרים","ומעות","שהחלידו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (ownerExpert : Bool) :
    ((words.drop 31).take 7 = ["בשלשה", "לקוחות", "אבל", "לא", "בשלשה", "שאין", "לקוחות"] ∧
     (words.drop 42).take 4 = ["אפילו", "אחד", "מהם", "בעלים"]) ∧
    (panel220 true true ownerExpert = true ↔ ownerExpert = true) := by
  refine ⟨by decide, ?_⟩
  cases ownerExpert <;> decide

end Talmud.AssessingDepreciatedSecondTithe
