import VerifiedTalmud.Catalog
/-! 43b:10–12. The flags mark that the gentile creditor has sealed the slave as his and that the set date arrived. Rav Huna bar Yehuda explains “his law” as a seal, so the seal alone frees him. The flags are as before. A field cannot be sealed, so Rav Sheshet explains “his law” as the date set for the debt: when it arrives the slave goes free. -/
namespace Talmud.SealOrTimeForTheGentilesLaw
open Catalog

def paragraph10 : List String := ["ת\"ר", "לוה", "עליו", "מן", "העובד", "כוכבים", "כיון", "שעשה", "לו", "עובד", "כוכבים", "נמוסו", "יצא", "לחירות", "מאי", "נמוסו", "אמר", "רב", "הונא", "בר", "יהודה", "נשקי"]
def paragraph11 : List String := ["מתיב", "רב", "ששת", "האריסין", "והחכירות", "ואריסי", "בתי", "אבות", "ועובד", "כוכבים", "שמשכן", "שדהו", "לישראל", "אע\"פ", "שעשה", "לו", "נמוסו", "פטורה", "מן", "המעשר"]
def paragraph12 : List String := ["ואי", "ס\"ד", "נשקי", "שדה", "בת", "נשקי", "היא", "אלא", "א\"ר", "ששת", "זמן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev freedAt (sealMeaning dateArrived sealed : Bool) : Bool := if sealMeaning then sealed else dateArrived
abbrev explainer (sealMeaning : Bool) : Person := if sealMeaning then «rav-huna-bar-yehuda» else «rav-sheshet»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 17).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 23).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 14).take 8 = ["מאי", "נמוסו", "אמר", "רב", "הונא", "בר", "יהודה", "נשקי"]) ∧
    ((freedAt true d s = true ↔ s = true) ∧ explainer true = «rav-huna-bar-yehuda») := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (d s : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 51).take 2 = ["ששת", "זמן"]) ∧
    ((freedAt false d s = true ↔ d = true) ∧ explainer false = «rav-sheshet») := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.SealOrTimeForTheGentilesLaw
