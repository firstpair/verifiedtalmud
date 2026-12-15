import VerifiedTalmud.Catalog
/-! 23a:3. The first coordinate identifies the eater of forbidden fat for the sin offering and the second the eater of sacrificial fat for the guilt offering. True identifies the first person. Model acceptance of the joint procedure separately from its ability to assign distinct recipients. -/
namespace Talmud.TwoPiecesAndConditionalCredit
open Catalog

def words : List String := ["חתיכת", "חלב", "וחתיכת", "קודש", "אכל", "אחת", "מהן", "ואינו", "יודע", "איזה", "מהן", "אכל", "מביא", "אשם", "תלוי", "אכל", "את", "השניה", "מביא", "חטאת", "ואשם", "ודאי", "אכל", "אחד", "את", "הראשונה", "ובא", "אחר", "ואכל", "את", "השניה", "זה", "מביא", "אשם", "תלוי", "וזה", "מביא", "אשם", "תלוי", "רבי", "שמעון", "אומר", "שניהן", "מביאין", "חטאת", "ואשם", "ר'", "יוסי", "אומר", "אין", "שנים", "מביאין", "חטאת", "ואשם", "אחד"]

abbrev credit (firstAteFat : Bool) := (firstAteFat, !firstAteFat)
abbrev sharedPair (shimon : Bool) := shimon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 39).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 46).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 9 = ["אכל", "אחד", "את", "הראשונה", "ובא", "אחר", "ואכל", "את", "השניה"] ∧
     (words.drop 39).take 7 = ["רבי", "שמעון", "אומר", "שניהן", "מביאין", "חטאת", "ואשם"]) ∧
    ((credit f).1 ≠ (credit f).2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 46).take 9 = ["ר'", "יוסי", "אומר", "אין", "שנים", "מביאין", "חטאת", "ואשם", "אחד"]) ∧
    ((credit f).1 ≠ (credit f).2 ∧ sharedPair false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoPiecesAndConditionalCredit
