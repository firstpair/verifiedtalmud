import VerifiedTalmud.Catalog
/-! 89a:24. The flags mark Rabbi Shimon’s view and that the blood was sprinkled; the lamb is already slaughtered. On the first view withdrawal ends at slaughter. The flag marks that the blood was sprinkled. Rabbi Shimon (shimon-bar-yochai, in a baraita) lets one withdraw until the sprinkling, even after slaughter. -/
namespace Talmud.RabbiShimonOnLateWithdrawal
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "נמנין", "ומושכין", "את", "ידיהן", "ממנו", "עד", "שישחט", "רבי", "שמעון", "אומר", "נמנין", "עד", "שישחט", "ומושכין", "עד", "שיזרק", "הדם:"]

abbrev mayWithdraw (shimonView slaughtered sprinkled : Bool) : Bool := !slaughtered || (shimonView && !sprinkled)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["נמנין", "ומושכין", "את", "ידיהן", "ממנו", "עד", "שישחט"]) ∧
    (mayWithdraw false true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 4 = ["ומושכין", "עד", "שיזרק", "הדם:"]) ∧
    (mayWithdraw true true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiShimonOnLateWithdrawal
