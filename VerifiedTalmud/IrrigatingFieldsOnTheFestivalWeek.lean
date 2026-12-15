import VerifiedTalmud.Catalog
/-! 2b:15–16. The flags mark that the concern there is only exertion and that the irrigation prevents a loss. Where there is a loss the Rabbis permitted the exertion. The flags mark that irrigation counts as sowing or plowing (on either view) and that the act is irrigation. Sowing and plowing are forbidden in the Sabbatical Year, so permitting it needs explanation. -/
namespace Talmud.IrrigatingFieldsOnTheFestivalWeek
open Catalog

def paragraph15 : List String := ["תנן", "משקין", "בית", "השלחין", "במועד", "ובשביעית"]
def paragraph16 : List String := ["בשלמא", "מועד", "משום", "טירחא", "הוא", "ובמקום", "פסידא", "שרו", "רבנן", "אלא", "שביעית", "בין", "למאן", "דאמר", "משום", "זורע", "ובין", "למאן", "דאמר", "משום", "חורש", "זריעה", "וחרישה", "בשביעית", "מי", "שרי"]

def words : List String := paragraph15 ++ paragraph16
abbrev moedPermits (onlyBother avoidsLoss : Bool) : Bool := onlyBother && avoidsLoss
abbrev shviitQuestion (countsAsWork irrigation : Bool) : Bool := countsAsWork && irrigation

theorem textualCase (b l : Bool) :
    ((words.drop 1).take 5 = ["משקין", "בית", "השלחין", "במועד", "ובשביעית"]) ∧
    (moedPermits b l = true ↔ b = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

theorem consequence (w i : Bool) :
    ((words.drop 27).take 5 = ["זריעה", "וחרישה", "בשביעית", "מי", "שרי"]) ∧
    (shviitQuestion w i = true ↔ w = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.IrrigatingFieldsOnTheFestivalWeek
