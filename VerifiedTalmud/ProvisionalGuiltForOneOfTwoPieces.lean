import VerifiedTalmud.Catalog
/-! 23a:4–5. The flags mark that he ate both pieces and Rabbi Akiva’s view. One piece: a sin offering, and on Rabbi Akiva’s view also a provisional guilt offering; both pieces: two sin offerings and a definite guilt offering. The flags mark Rabbi Shimon’s view and Rabbi Yose’s. Rabbi Shimon lets them bring one together; Rabbi Yose holds that two do not bring one. -/
namespace Talmud.ProvisionalGuiltForOneOfTwoPieces
open Catalog

def paragraph4 : List String := ["חתיכת", "חלב", "וחתיכת", "חלב", "קודש", "אכל", "אחת", "מהן", "ואין", "יודע", "איזו", "מהן", "אכל", "מביא", "חטאת", "רבי", "עקיבא", "אומר", "אף", "אשם", "תלוי", "אכל", "את", "השניה", "מביא", "שני", "חטאות", "ואשם", "ודאי"]
def paragraph5 : List String := ["אכל", "אחד", "את", "הראשונה", "ובא", "אחר", "ואכל", "את", "השניה", "זה", "מביא", "חטאת", "וזה", "מביא", "חטאת", "רבי", "עקיבא", "אומר", "זה", "וזה", "מביאין", "אשם", "תלוי", "ר'", "שמעון", "אומר", "זה", "מביא", "חטאת", "וזה", "מביא", "חטאת", "ושניהן", "מביאין", "אשם", "אחד", "רבי", "יוסי", "אומר", "אין", "שניהן", "מביאין", "אשם", "אחד"]

def words : List String := paragraph4 ++ paragraph5
abbrev offerings (ateBoth akivaView : Bool) : Nat := (if ateBoth then 2 else 1) + (if !ateBoth && akivaView then 1 else 0) + (if ateBoth then 1 else 0)
abbrev sharedGuilt (shimonView yoseView : Bool) : Bool := shimonView && !yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 4 = ["רבי", "עקיבא", "אומר", "אף"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 53).take 5 = ["שמעון", "אומר", "זה", "מביא", "חטאת"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 65).take 5 = ["רבי", "יוסי", "אומר", "אין", "שניהן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["חתיכת", "חלב", "וחתיכת", "חלב", "קודש"]) ∧
    (offerings false false = 1 ∧ offerings false true = 2 ∧ offerings true a = 3) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 61).take 4 = ["ושניהן", "מביאין", "אשם", "אחד"]) ∧
    (sharedGuilt true false = true ∧ sharedGuilt s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProvisionalGuiltForOneOfTwoPieces
