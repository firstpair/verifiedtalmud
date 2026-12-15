import VerifiedTalmud.Catalog
/-! 26b:6–7. Bird pairs are allocated only by the owner’s purchase or by the priest’s act. The first flag is the owner’s purchase; the second the priest’s act. The rule of unallocated funds was learned only for money, yet Rav Ḥisda treats birds as allocable. The first flag is the owner’s purchase; the second the priest’s act. -/
namespace Talmud.NestsAreAllocated
open Catalog

def paragraph6 : List String := ["וכי", "תימא", "ה\"נ", "אלא", "הא", "דאמר", "רב", "חסדא", "אין", "הקינין", "מתפרשות", "אלא", "אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן"]
def paragraph7 : List String := ["אמאי", "הא", "מעות", "גמירין", "לה"]

def words : List String := paragraph6 ++ paragraph7
abbrev allocated (ownerTook priestActed : Bool) : Bool := ownerTook || priestActed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (o p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 10 = ["אין", "הקינין", "מתפרשות", "אלא", "אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן"]) ∧
    (allocated true p = true ∧ allocated o true = true ∧ allocated false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem consequence (q : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 18).take 5 = ["אמאי", "הא", "מעות", "גמירין", "לה"]) ∧
    (allocated true false = true ∧ allocated false q = q) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.NestsAreAllocated
