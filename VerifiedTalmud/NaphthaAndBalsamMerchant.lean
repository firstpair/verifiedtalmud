import VerifiedTalmud.Catalog
/-! 39a:1. The first flag marks a fragrant ware, the second a foul-smelling one; naphtha is foul. Balsam is fragrant, so the merchant measures with him that both may be perfumed. -/
namespace Talmud.NaphthaAndBalsamMerchant
open Catalog

def words : List String := ["בא", "למדוד", "נפט", "אומר", "לו", "מדוד", "אתה", "לעצמך", "בא", "למדוד", "אפרסמון", "אומר", "לו", "המתן", "לי", "עד", "שאמדוד", "עמך", "כדי", "שנתבסם", "אני", "ואתה"]

abbrev measuresWithYou (fragrant foulSmelling : Bool) := fragrant && !foulSmelling
abbrev measureYourself (fragrant foulSmelling : Bool) := foulSmelling

theorem textualCase (f : Bool) :
    ((words.drop 0).take 8 = ["בא", "למדוד", "נפט", "אומר", "לו", "מדוד", "אתה", "לעצמך"]) ∧
    (measureYourself false true = true ∧ measuresWithYou f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g : Bool) :
    ((words.drop 13).take 5 = ["המתן", "לי", "עד", "שאמדוד", "עמך"]) ∧
    (measuresWithYou true false = true ∧ measureYourself g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NaphthaAndBalsamMerchant
