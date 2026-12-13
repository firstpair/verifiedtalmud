import VerifiedTalmud.Catalog
/-! 87b:1. Rav Yehuda reports Rav’s interpretation of the earlier command. Model the dispute about whether it included travel limits. Only a journey beyond the limit with other Shabbat obligations observed distinguishes the two readings. With the other obligations observed, the answer to whether a journey complied identifies the rule exactly when the traveler went beyond the boundary. -/
namespace Talmud.AhaAndTheCommandAtMarah
open Catalog

def words : List String := ["לחנייתן", "רב", "אחא", "בר", "יעקב", "אמר", "למסען", "וקמיפלגי", "בשבת", "דמרה", "דכתיב", "(דברים", "ה,", "יא)", "כאשר", "צוך", "ה'", "אלהיך", "ואמר", "רב", "יהודה", "אמר", "רב", "כאשר", "צוך", "במרה", "מר", "סבר", "אשבת", "איפקוד", "אתחומין", "לא", "איפקוד", "ומר", "סבר", "אתחומין", "נמי", "איפקוד"]

def comply (kept stayed limit : Bool) := kept && (!limit || stayed)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 19).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 3 = ["כאשר", "צוך", "במרה"] ∧
     (words.drop 28).take 5 = ["אשבת", "איפקוד", "אתחומין", "לא", "איפקוד"] ∧
     (words.drop 35).take 3 = ["אתחומין", "נמי", "איפקוד"]) ∧
    (comply k s true ≠ comply k s false ↔ k = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 1 = ["לחנייתן"] ∧
     (words.drop 6).take 1 = ["למסען"] ∧
     (words.drop 7).take 3 = ["וקמיפלגי", "בשבת", "דמרה"]) ∧
    ((∀ a b, comply true s a = comply true s b → a = b) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AhaAndTheCommandAtMarah
