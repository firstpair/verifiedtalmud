import VerifiedTalmud.Catalog
/-! 85a:1–2. The record stores whether each holds that the benefit of discretion counts as money. All hold that the benefit of discretion is not money. The second flag marks gifts already separated, where no dispute remains. -/
namespace Talmud.BenefitOfDiscretionDispute
open Catalog

def paragraph1 : List String := ["דרבי", "סבר", "טובת", "הנאה", "ממון", "ורבי", "יוסי", "בר", "רבי", "יהודה", "סבר", "טובת", "הנאה", "אינה", "ממון"]
def paragraph2 : List String := ["לא", "דכולי", "עלמא", "טובת", "הנאה", "אינה", "ממון", "אלא", "הכא", "במתנות", "שלא", "הורמו", "קא", "מיפלגי"]

def words : List String := paragraph1 ++ paragraph2
abbrev holdsMoney (p : Person) : Option Bool := if p = «rabi» then some true else if p = «rabbi-yose-b-yehudah» then some false else none
abbrev agreed (benefitIsMoney giftsSeparated : Bool) := !benefitIsMoney && giftsSeparated

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["דרבי", "סבר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 4 = ["יוסי", "בר", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 5 = ["דרבי", "סבר", "טובת", "הנאה", "ממון"]) ∧
    (holdsMoney «rabi» = some true ∧ holdsMoney «rabbi-yose-b-yehudah» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 16).take 6 = ["דכולי", "עלמא", "טובת", "הנאה", "אינה", "ממון"] ∧
     (words.drop 24).take 5 = ["במתנות", "שלא", "הורמו", "קא", "מיפלגי"]) ∧
    (agreed false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BenefitOfDiscretionDispute
