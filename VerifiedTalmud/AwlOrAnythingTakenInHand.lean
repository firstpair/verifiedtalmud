import VerifiedTalmud.Catalog
/-! 4b:10–12. The first flag selects Rabbi’s reading; the second says the tool is of metal; the third that it is held in the hand. Rabbi Yosei son of Rabbi Yehuda reads “and you shall take” as including anything taken by hand. Rabbi reads “awl” as a detail that defines the generalization: just as an awl is of metal, so any metal tool, which is why Ravina asks Ameimar how Rabbi can expound amplifications. -/
namespace Talmud.AwlOrAnythingTakenInHand
open Catalog

def paragraph10 : List String := ["א\"ל", "רבינא", "לאמימר", "רבי", "דריש", "ריבויי", "ומיעוטי", "והא", "רבי", "כללי", "ופרטי", "דריש"]
def paragraph11 : List String := ["דתניא", "(דברים", "טו,", "יז)", "מרצע", "אין", "לי", "אלא", "מרצע", "מנין", "לרבות", "הסול", "והסירה", "המחט", "והמקדח", "והמכתב", "ת\"ל", "(דברים", "טו,", "יז)", "ולקח'", "כל", "דבר", "שנלקח", "ביד", "דברי", "ר'", "יוסי", "בר'", "יהודה", "רבי", "אומר", "מרצע", "מה", "מרצע", "מיוחד", "של", "מתכת", "אף", "כל", "של", "מתכת"]
def paragraph12 : List String := ["ואמרינן", "במאי", "קא", "מיפלגי", "רבי", "דריש", "כללי", "ופרטי", "ורבי", "יוסי", "בר'", "יהודה", "דריש"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev validPiercingTool (rabbiView metal handHeld : Bool) : Bool := if rabbiView then metal else handHeld

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 2 = ["רבינא", "לאמימר"]) else
  if p = «amemar» then decide ((words.drop 2).take 2 = ["לאמימר", "רבי"]) else
  if p = «rabi» then decide ((words.drop 42).take 3 = ["רבי", "אומר", "מרצע"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 38).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (m h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 33).take 4 = ["כל", "דבר", "שנלקח", "ביד"]) ∧
    (validPiercingTool false m h = h) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

theorem consequence (m h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 50).take 4 = ["אף", "כל", "של", "מתכת"]) ∧
    (validPiercingTool true m h = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

end Talmud.AwlOrAnythingTakenInHand
