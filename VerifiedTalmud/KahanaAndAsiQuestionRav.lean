import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.BrokenAxReturnedWithPayment
/-! 96b:20. Kahana and Asi address Rav. The ruling on 97a, paragraph 2, names the same pair in order. Leave the numbered identity of Rav Kahana open. Apply the payment function from Bava Metzia 97a. Value the returned broken tool at no more than its original value. The resolution is supplied by the later ruling, not by Rav’s silence. -/
namespace Talmud.KahanaAndAsiQuestionRav
open Catalog

def words : List String := ["א\"ל", "רב", "כהנא", "ורב", "אסי", "לרב"]

abbrev question1250 := ([«rav-kahana-unspecified-bavli»,«rav-assi»],«rav»)
abbrev answer1250 := Talmud.BrokenAxReturnedWithPayment.paragraph2.take 5

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 1).take 2 = ["רב", "כהנא"]) else
  if p = «rav-assi» then decide ((words.drop 3).take 2 = ["ורב", "אסי"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["לרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["א\"ל", "רב", "כהנא", "ורב", "אסי", "לרב"]) ∧
    (question1250.2 ∉ question1250.1 ∧ answer1250 = ["והלכתא","כרב","כהנא","ורב","אסי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (whole broken : Nat) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 5 = ["רב", "כהנא", "ורב", "אסי", "לרב"]) ∧
    (broken ≤ whole → broken + Talmud.BrokenAxReturnedWithPayment.payment whole broken = whole) := by
  refine ⟨by decide, ?_⟩
  unfold Talmud.BrokenAxReturnedWithPayment.payment
  omega

end Talmud.KahanaAndAsiQuestionRav
