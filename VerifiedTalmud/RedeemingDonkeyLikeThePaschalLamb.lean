import VerifiedTalmud.Catalog
/-! 12a:8–9. Rav Ashi questions Mar Zutra. The first flag marks a derivation from the Paschal lamb, the second the amplifying repetition “you shall redeem, you shall redeem”, which lifts the requirement. The verbal analogy rests on the word lamb in both places, once each. -/
namespace Talmud.RedeemingDonkeyLikeThePaschalLamb
open Catalog

def paragraph8 : List String := ["א\"ל", "רב", "אשי", "למר", "זוטרא", "מאי", "דעתיך", "דילפת", "מפסח", "אי", "מה", "להלן", "זכר", "תמים", "ובן", "שנה", "אף", "כאן", "זכר", "תמים", "ובן", "שנה", "תפדה", "תפדה", "ריבה"]
def paragraph9 : List String := ["אי", "תפדה", "תפדה", "ריבה", "אפילו", "בן", "פקועה", "נמי", "א\"כ", "שה", "שה", "מאי", "אהני", "ליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustMatchPaschal (derivedFromPaschal amplified : Bool) := derivedFromPaschal && !amplified
abbrev lambTerms (first second : Nat) : Nat := first + second

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["א\"ל", "רב", "אשי", "למר"]) else
  if p = «mar-zutra» then decide ((words.drop 3).take 3 = ["למר", "זוטרא", "מאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 10).take 12 = ["מה", "להלן", "זכר", "תמים", "ובן", "שנה", "אף", "כאן", "זכר", "תמים", "ובן", "שנה"]) ∧
    (mustMatchPaschal true false = true ∧ mustMatchPaschal true true = false ∧ mustMatchPaschal false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 33).take 6 = ["א\"כ", "שה", "שה", "מאי", "אהני", "ליה"]) ∧
    (a = 1 → b = 1 → lambTerms a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold lambTerms
  omega

end Talmud.RedeemingDonkeyLikeThePaschalLamb
