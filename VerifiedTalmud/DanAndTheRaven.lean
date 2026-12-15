import VerifiedTalmud.Catalog
/-! 67b:3–4. Category 1 is the ways of the Amorite, 2 idol worship, 0 neither. The first tanna counts the saying among the ways of the Amorite; Rabbi Yehuda says Dan is a name of idol worship. First flag: he addresses the bird; second: he asks it to turn for his good. The omen-seeking address is listed among the ways of the Amorite. -/
namespace Talmud.DanAndTheRaven
open Catalog

def paragraph3 : List String := ["דונו", "דני", "יש", "בו", "משום", "דרכי", "האמורי", "ר'", "יהודה", "אומר", "אין", "דן", "אלא", "לשון", "ע\"ז", "שנאמר", "(עמוס", "ח,", "יד)", "הנשבעים", "באשמת", "שומרון", "ואמרו", "חי", "אלהיך", "דן"]
def paragraph4 : List String := ["האומר", "לעורב", "צרח", "ולעורבתא", "שריקי", "והחזירי", "לי", "זנביך", "לטובה", "יש", "בו", "משום", "דרכי", "האמורי"]

def words : List String := paragraph3 ++ paragraph4
abbrev category (saysDan yehudaView : Bool) : Nat := if !saysDan then 0 else if yehudaView then 2 else 1
abbrev amoriteSaying (addressesBird asksForGood : Bool) : Bool := addressesBird && asksForGood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["אין", "דן", "אלא", "לשון"]) ∧
    (category true false = 1 ∧ category true true = 2 ∧ category false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 4 = ["והחזירי", "לי", "זנביך", "לטובה"]) ∧
    (amoriteSaying true true = true ∧ amoriteSaying false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DanAndTheRaven
