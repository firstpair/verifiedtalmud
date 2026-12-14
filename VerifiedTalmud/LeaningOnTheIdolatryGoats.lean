import VerifiedTalmud.Catalog
/-! 92a:16–17. The first flag marks the bull, the second Rabbi Shimon’s view. Rabbi Yehuda: only the bull requires leaning; Rabbi Shimon: the goats too, though not by the elders. Rabbi Yehuda is rabbi-yehudah-b-ilai and Rabbi Shimon shimon-bar-yochai. Rabbi Shimon: Aaron (1) leans on the goats, not the elders; for Rabbi Yehuda no one does (0). -/
namespace Talmud.LeaningOnTheIdolatryGoats
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "(ויקרא", "ד,", "טו)", "וסמכו", "זקני", "העדה", "את", "ידיהם", "על", "ראש", "הפר", "פר", "טעון", "סמיכה", "ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה", "דברי", "ר'", "יהודה"]
def paragraph17 : List String := ["ר'", "שמעון", "אומר", "פר", "טעון", "סמיכה", "בזקנים", "ואין", "שעירי", "עבודת", "כוכבים", "טעון", "סמיכה", "בזקנים", "אלא", "באהרן"]

def words : List String := paragraph16 ++ paragraph17
abbrev leaning (bull shimonView : Bool) : Bool := bull || shimonView
abbrev leanerOnGoat (shimonView : Bool) : Nat := if shimonView then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 9 = ["פר", "טעון", "סמיכה", "ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה"]) ∧
    (leaning b s = true ↔ (b = true ∨ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 9 = ["ואין", "שעירי", "עבודת", "כוכבים", "טעון", "סמיכה", "בזקנים", "אלא", "באהרן"]) ∧
    (leanerOnGoat true = 1 ∧ leanerOnGoat false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeaningOnTheIdolatryGoats
