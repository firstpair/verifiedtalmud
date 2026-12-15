import VerifiedTalmud.Catalog
/-! 16a:6. Limit Rava’s reasoning to idol worship. Treat the built house as assembled from formerly detached material. Take the prohibition of the worshipped house and the exemption for natural attachments as premises. -/
namespace Talmud.TheHouseAndTheMountainInRavasArgument
open Catalog

def words : List String := ["אמר", "רבא", "פשיטא", "לי", "תלוש", "ולבסוף", "חברו", "לענין", "עבודת", "כוכבים", "הוי", "תלוש", "דאמר", "מר", "המשתחוה", "לבית", "שלו", "אסרו", "ואי", "ס\"ד", "הוי", "מחובר", "(דברים", "יב,", "ב)", "אלהיהם", "על", "ההרים", "ולא", "ההרים", "אלהיהם"]

abbrev exemptAsAttached (originallyDetached nowAttached : Bool) := nowAttached && !originallyDetached

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["תלוש", "ולבסוף", "חברו", "לענין", "עבודת", "כוכבים", "הוי", "תלוש"]) ∧
    (exemptAsAttached true true = false ∧ exemptAsAttached false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (natural forbidden : Prop) (house : forbidden) (mountainRule : natural → ¬ forbidden) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["המשתחוה", "לבית", "שלו", "אסרו"] ∧
     (words.drop 28).take 3 = ["ולא", "ההרים", "אלהיהם"]) ∧
    (¬ natural) := by
  refine ⟨by decide, ?_⟩
  exact fun h => mountainRule h house

end Talmud.TheHouseAndTheMountainInRavasArgument
