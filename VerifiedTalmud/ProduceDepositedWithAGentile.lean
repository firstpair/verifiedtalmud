import VerifiedTalmud.Catalog
/-! 11b:4–5. Keepers are 0 a Samaritan or am ha’aretz, 1 a gentile; statuses are 0 its presumption, 1 doubtfully tithed, 2 like the gentile’s produce. With the first keepers it keeps its presumption on either view. The first tanna treats it as the gentile’s produce; Rabbi Shimon says it is doubtfully tithed. -/
namespace Talmud.ProduceDepositedWithAGentile
open Catalog

def paragraph4 : List String := ["תנן", "התם", "המפקיד", "פירותיו", "אצל", "הכותי", "ואצל", "עם", "הארץ", "בחזקתן", "למעשר", "ולשביעית"]
def paragraph5 : List String := ["אצל", "העובד", "כוכבים", "כפירותיו", "ר\"ש", "אומר", "דמאי"]

def words : List String := paragraph4 ++ paragraph5
abbrev statusOf (keeper : Nat) (shimonView : Bool) : Nat := if keeper == 0 then 0 else if shimonView then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 3 = ["בחזקתן", "למעשר", "ולשביעית"]) ∧
    (statusOf 0 s = 0) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 4 = ["אצל", "העובד", "כוכבים", "כפירותיו"]) ∧
    (statusOf 1 false = 2 ∧ statusOf 1 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProduceDepositedWithAGentile
