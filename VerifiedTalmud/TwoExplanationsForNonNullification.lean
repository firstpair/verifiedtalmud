import VerifiedTalmud.Catalog
/-! 22b:1–7. Compare identity of kind with eligibility of both components for the altar. Each rule tests just the proposed ground. The cited case satisfies both conditions. For each view there is a further case with only its favored condition. -/
namespace Talmud.TwoExplanationsForNonNullification
open Catalog

def paragraph1 : List String := ["מכאן", "לעולין", "שאין", "מבטלין", "זה", "את", "זה", "ורבי", "יהודה", "סבר", "מכאן", "למין", "במינו", "שאינו", "בטל"]
def paragraph2 : List String := ["רבנן", "סברי", "מכאן", "לעולין", "שאין", "מבטלין", "זה", "את", "זה", "ודלמא", "משום", "דמין", "במינו", "הוא"]
def paragraph3 : List String := ["אי", "אשמעינן", "מין", "במינו", "ולא", "אשמעינן", "עולין", "כדקא", "אמרת", "השתא", "דאשמעינן", "עולין", "משום", "דעולין"]
def paragraph4 : List String := ["ודלמא", "עד", "דאיכא", "מין", "במינו", "ועולין", "קשיא"]
def paragraph5 : List String := ["ור'", "יהודה", "סבר", "מכאן", "למין", "במינו", "שאינו", "בטל", "ודלמא", "משום", "דעולין", "הוא"]
def paragraph6 : List String := ["אי", "אשמעינן", "עולין", "מין", "בשאינו", "מינו", "כדקאמרת", "השתא", "דאשמעינן", "מין", "במינו", "משום", "דמין", "במינו", "הוא"]
def paragraph7 : List String := ["ודילמא", "עד", "דאיכא", "מין", "במינו", "ועולין", "קשיא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev noNullification (yehuda altar same : Bool) := if yehuda then same else altar
abbrev joint (altar same : Bool) := altar && same

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 8 = ["ורבי", "יהודה", "סבר", "מכאן", "למין", "במינו", "שאינו", "בטל"] ∧
     (words.drop 15).take 9 = ["רבנן", "סברי", "מכאן", "לעולין", "שאין", "מבטלין", "זה", "את", "זה"]) ∧
    ((noNullification true a s ≠ noNullification false a s) ↔ a ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 77).take 7 = ["ודילמא", "עד", "דאיכא", "מין", "במינו", "ועולין", "קשיא:"]) ∧
    (noNullification y true true = joint true true ∧ noNullification y (!y) y ≠ joint (!y) y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TwoExplanationsForNonNullification
