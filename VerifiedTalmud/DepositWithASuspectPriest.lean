import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 61b:4–6. The first flag says the produce is in an earthenware vessel with a tight seal, the second that an impure person moved it. Rabbi Ile’a (catalog rabbi-ilaa) speaks of the sealed vessel; the Gemara then objects that a menstruating wife could move it. The first flag says the produce was made susceptible to impurity, the second that the depositary is a priest suspected about impure teruma. Produce not yet susceptible may be deposited with him; susceptible produce may not. -/
namespace Talmud.DepositWithASuspectPriest
open Catalog

def paragraph4 : List String := ["א\"ר", "אילעא", "הכא", "במאי", "עסקינן", "בכלי", "חרש", "המוקף", "צמיד", "פתיל"]
def paragraph5 : List String := ["וליחוש", "שמא", "תסיטנו", "אשתו", "נדה"]
def paragraph6 : List String := ["אלא", "א\"ר", "ירמיה", "לא", "קשיא", "כאן", "בפירות", "שהוכשרו", "כאן", "בפירות", "שלא", "הוכשרו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev depositOk (sealedVessel movedByImpure : Bool) : Bool := sealedVessel && !movedByImpure
abbrev safeDeposit (madeSusceptible suspectPriest : Bool) : Bool := !madeSusceptible || !suspectPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 0).take 2 = ["א\"ר", "אילעא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 15).take 3 = ["אלא", "א\"ר", "ירמיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 5 = ["בכלי", "חרש", "המוקף", "צמיד", "פתיל"]) ∧
    (depositOk true false = true ∧ depositOk s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 20).take 7 = ["כאן", "בפירות", "שהוכשרו", "כאן", "בפירות", "שלא", "הוכשרו"]) ∧
    (safeDeposit false p = true ∧ safeDeposit true true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DepositWithASuspectPriest
