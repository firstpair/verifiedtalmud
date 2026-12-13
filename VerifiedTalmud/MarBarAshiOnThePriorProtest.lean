import VerifiedTalmud.Catalog
/-! 19b:5. Of the two explanations offered by witnesses, only a report of prior protest against the transaction distinguishes Mar bar Rav Ashi from Rav Naḥman. Both reject the trust-document explanation. If switching from one explanation to the other changes credibility while the authority stays fixed, the authority must be Mar bar Rav Ashi and the two explanations must differ. -/
namespace Talmud.MarBarAshiOnThePriorProtest
open Catalog

def words : List String := ["אר\"נ", "עדים", "שאמרו", "אמנה", "היו", "דברינו", "אין", "נאמנין", "מודעא", "היו", "דברינו", "אין", "נאמנין", "מר", "בר", "רב", "אשי", "אמר", "אמנה", "היו", "דברינו", "אין", "נאמנין", "מודעא", "היו", "דברינו", "נאמנין", "מ\"ט", "האי", "ניתן", "ליכתב", "והאי", "לא", "ניתן", "ליכתב"]

def credit (mar protest : Bool) := mar && protest

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 1 = ["אר\"נ"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 13).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 3).take 10 = ["אמנה", "היו", "דברינו", "אין", "נאמנין", "מודעא", "היו", "דברינו", "אין", "נאמנין"] ∧
     (words.drop 23).take 4 = ["מודעא", "היו", "דברינו", "נאמנין"]) ∧
    (credit true p ≠ credit false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 13).take 10 = ["מר", "בר", "רב", "אשי", "אמר", "אמנה", "היו", "דברינו", "אין", "נאמנין"] ∧
     (words.drop 28).take 7 = ["האי", "ניתן", "ליכתב", "והאי", "לא", "ניתן", "ליכתב"]) ∧
    (credit m a ≠ credit m b ↔ m = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> cases b <;> decide

end Talmud.MarBarAshiOnThePriorProtest
