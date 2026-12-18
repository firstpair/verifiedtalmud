import VerifiedTalmud.Catalog
/-! 17b:13. The flag says whether he is pierced. “He shall serve him”: the master himself, not his son or daughter. For one sold to a gentile Ḥizkiya cites “with his buyer”, not the buyer’s heirs. -/
namespace Talmud.PiercedSlaveServesNoHeir
open Catalog

def words : List String := ["הנרצע", "והנמכר", "לעובד", "כוכבים", "אינו", "עובד", "לא", "את", "הבן", "ולא", "את", "הבת:", "נרצע", "דכתיב", "(שמות", "כא,", "ו)", "ורצע", "אדוניו", "את", "אזנו", "במרצע", "ועבדו", "לעולם", "ולא", "את", "הבן", "ואת", "הבת", "נמכר", "לעובד", "כוכבים", "מנין", "אמר", "חזקיה", "אמר", "קרא", "(ויקרא", "כה,", "נ)", "וחשב", "עם", "קונהו", "ולא", "עם", "יורשי", "קונהו"]

abbrev servesHeir2417 (pierced : Bool) : Bool := !pierced

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 33).take 2 = ["אמר", "חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 4).take 8 = ["אינו", "עובד", "לא", "את", "הבן", "ולא", "את", "הבת:"]) ∧
    (servesHeir2417 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 17).take 7 = ["ורצע", "אדוניו", "את", "אזנו", "במרצע", "ועבדו", "לעולם"]) ∧
    (servesHeir2417 true = false ∧ servesHeir2417 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiercedSlaveServesNoHeir
