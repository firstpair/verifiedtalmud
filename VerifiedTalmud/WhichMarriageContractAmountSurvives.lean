import VerifiedTalmud.Catalog
/-! 90a:5–6. Measure the two principal amounts in dinars. Exclude any fresh undertaking. Compare the old supplement under the two readings for either principal. -/
namespace Talmud.WhichMarriageContractAmountSurvives
open Catalog

def paragraph5 : List String := ["אימא", "אף", "מה", "שחידשו", "והא", "לא", "תני", "הכי", "חידשו", "נוטלת", "מה", "שחידשו", "לא", "חידשו", "בתולה", "גובה", "מאתים", "ואלמנה", "מנה", "תיובתא", "דרב", "יהודה"]
def paragraph6 : List String := ["רב", "יהודה", "מתניתין", "אטעיתיה", "הוא", "סבר", "כתובתה", "קיימת", "אכולה", "מילתא", "קאי", "ולא", "היא", "אעיקר", "כתובה", "קאי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev principal (virgin : Bool) : Nat := if virgin then 200 else 100
abbrev survives (base oldExtra : Nat) (whole : Bool) := base + if whole then oldExtra else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 7 = ["לא", "חידשו", "בתולה", "גובה", "מאתים", "ואלמנה", "מנה"]) ∧
    (principal true = 2 * principal false ∧ principal true - principal false = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b x : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 22).take 4 = ["רב", "יהודה", "מתניתין", "אטעיתיה"] ∧
     (words.drop 30).take 8 = ["אכולה", "מילתא", "קאי", "ולא", "היא", "אעיקר", "כתובה", "קאי:"]) ∧
    (survives b x true = survives b x false ↔ x = 0) := by
  refine ⟨by decide, ?_⟩
  simp [survives]

end Talmud.WhichMarriageContractAmountSurvives
