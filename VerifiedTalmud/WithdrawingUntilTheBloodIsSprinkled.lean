import VerifiedTalmud.Catalog
/-! 89a:20–21. Stages are numbered 0 before slaughter, 1 slaughtered, 2 blood sprinkled. The first tanna allows withdrawal until the slaughter, Rabbi Shimon until the sprinkling. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai. Even after one group registered and the whole group withdrew, another group may register, provided it is before the slaughter. -/
namespace Talmud.WithdrawingUntilTheBloodIsSprinkled
open Catalog

def paragraph20 : List String := ["מתני׳", "לעולם", "נמנין", "עליו", "עד", "שיהיה", "בו", "כזית", "לכל", "אחד", "ואחד", "נמנין", "ומושכין", "את", "ידיהן", "ממנו", "עד", "שישחט", "רבי", "שמעון", "אומר", "עד", "שיזרק", "את", "הדם:"]
def paragraph21 : List String := ["גמ׳", "מאי", "קמ\"ל", "הא", "קמ\"ל", "דאע\"ג", "דאימני", "עליו", "חבורה", "זו", "חוזרת", "ונמנין", "עליו", "חבורה", "אחרת:"]

def words : List String := paragraph20 ++ paragraph21
abbrev mayWithdraw (stage : Nat) (shimonView : Bool) : Bool := stage < (if shimonView then 2 else 1)
abbrev mayRegister (stage : Nat) (otherGroupLeft : Bool) : Bool := stage < 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 4 = ["רבי", "שמעון", "אומר", "עד"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 11 = ["ומושכין", "את", "ידיהן", "ממנו", "עד", "שישחט", "רבי", "שמעון", "אומר", "עד", "שיזרק"]) ∧
    (mayWithdraw 0 false = true ∧ mayWithdraw 1 false = false ∧ mayWithdraw 1 true = true ∧ mayWithdraw 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 6 = ["חבורה", "זו", "חוזרת", "ונמנין", "עליו", "חבורה"]) ∧
    (∀ g : Bool, mayRegister 0 g = true ∧ mayRegister 1 g = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithdrawingUntilTheBloodIsSprinkled
