import VerifiedTalmud.Catalog
/-! 35a:2. Only the two subsequent acts in the report on someone who ate third-degree teruma. -/
namespace Talmud.ThirdDegreeTeruma
open Catalog

def words : List String := ["א\"ר", "יונתן", "אמר", "רבי", "האוכל", "שלישי", "של", "תרומה", "עצמה", "אסור", "לאכול", "ומותר", "ליגע"]

def named (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 1).take 1 = ["יונתן"]) else
  if p = «rabi» then decide ((words.drop 2).take 2 = ["אמר", "רבי"]) else
  false
def allowed (eating : Bool) := !eating

theorem contrast :
    named «rabbi-yonatan» = true ∧
    named «rabi» = true ∧
    (words.drop 4).take 5 = ["האוכל", "שלישי", "של", "תרומה", "עצמה"] ∧
    (words.drop 9).take 4 = ["אסור", "לאכול", "ומותר", "ליגע"] ∧
    (allowed true = false ∧ allowed false = true) := by
  decide

theorem scope :
    named «rabbi-yonatan» = true ∧
    named «rabi» = true ∧
    (words.drop 11).take 2 = ["ומותר", "ליגע"] ∧
    (¬ (∀ act : Bool, allowed act = false)) := by
  decide

end Talmud.ThirdDegreeTeruma
