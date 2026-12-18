import VerifiedTalmud.Catalog
/-! 87a:8–9. For two recipients, assume each must be covered by some document. A single document then requires sharing. Rav Ashi’s response allows two simultaneous deliveries. Two documents suffice to give each recipient a distinct one without changing the number of recipients. -/
namespace Talmud.TwoBeneficiariesAndTwoDocuments
open Catalog

def paragraph8 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ומאי", "שנא", "מהא", "דתניא", "הכותב", "כל", "נכסיו", "לשני", "עבדיו", "קנו", "ומשחררין", "זה", "את", "זה"]
def paragraph9 : List String := ["ולאו", "אוקימנא", "בשני", "שטרות"]

def words : List String := paragraph8 ++ paragraph9
abbrev shared1371 (beneficiaries documents : Nat) := documents < beneficiaries

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 10 = ["הכותב", "כל", "נכסיו", "לשני", "עבדיו", "קנו", "ומשחררין", "זה", "את", "זה"]) ∧
    (shared1371 2 1 ∧ ¬ shared1371 1 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 4 = ["ולאו", "אוקימנא", "בשני", "שטרות"]) ∧
    (d > 0 → (shared1371 2 d ↔ d = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold shared1371
  omega

end Talmud.TwoBeneficiariesAndTwoDocuments
