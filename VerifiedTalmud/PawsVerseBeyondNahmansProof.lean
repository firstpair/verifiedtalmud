import VerifiedTalmud.Catalog
/-! 70b:11. The first flag marks that Rav Naḥman bar Yitzḥak’s proof suffices, the second that the verse would otherwise be read wholly for another teaching. Rabbi Yitzḥak and the Sage of that other teaching are not linked, since the catalog has several entries for each. One from Rav Naḥman bar Yitzḥak and one from Rabbi Yitzḥak. -/
namespace Talmud.PawsVerseBeyondNahmansProof
open Catalog

def words : List String := ["ומאחר", "דנפקא", "ליה", "מדרב", "נחמן", "בר", "יצחק", "דרבי", "יצחק", "ל\"ל", "אי", "לאו", "דר'", "יצחק", "הוה", "אמינא", "כוליה", "לכדרבי", "הוא", "דאתא", "קמ\"ל"]

abbrev needsSecondProof (firstProofSuffices wholeVerseForOtherTeaching : Bool) := firstProofSuffices && wholeVerseForOtherTeaching
abbrev proofs (nahman yitzhak : Nat) : Nat := nahman + yitzhak

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 4 = ["מדרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 10 = ["אי", "לאו", "דר'", "יצחק", "הוה", "אמינא", "כוליה", "לכדרבי", "הוא", "דאתא"]) ∧
    (needsSecondProof true true = true ∧ needsSecondProof true false = false ∧ needsSecondProof false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 10 = ["ומאחר", "דנפקא", "ליה", "מדרב", "נחמן", "בר", "יצחק", "דרבי", "יצחק", "ל\"ל"]) ∧
    (a = 1 → b = 1 → proofs a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold proofs
  omega

end Talmud.PawsVerseBeyondNahmansProof
