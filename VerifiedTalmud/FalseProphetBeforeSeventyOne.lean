import VerifiedTalmud.Catalog
/-! 16a:6–7. The flags mark a false prophet and presumptuousness. The shared word presumptuousness links him to the rebellious elder. Seventy judges and one more, as for the rebellious elder. -/
namespace Talmud.FalseProphetBeforeSeventyOne
open Catalog

def paragraph6 : List String := ["לא", "את", "נביא", "השקר", "מנהני", "מילי"]
def paragraph7 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "אתיא", "הזדה", "הזדה", "מזקן", "ממרא", "מה", "להלן", "בשבעים", "ואחד", "אף", "כאן", "בשבעים", "ואחד"]

def words : List String := paragraph6 ++ paragraph7
abbrev greatSanhedrin (falseProphet presumptuous : Bool) : Bool := falseProphet && presumptuous
abbrev prophetCourt (seventy plusOne : Nat) : Nat := seventy + plusOne

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 5 = ["אתיא", "הזדה", "הזדה", "מזקן", "ממרא"]) ∧
    (greatSanhedrin f p = true → p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (s o : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 15).take 8 = ["מה", "להלן", "בשבעים", "ואחד", "אף", "כאן", "בשבעים", "ואחד"]) ∧
    (s = 70 → o = 1 → prophetCourt s o = 71) := by
  refine ⟨by decide, ?_⟩
  unfold prophetCourt
  omega

end Talmud.FalseProphetBeforeSeventyOne
