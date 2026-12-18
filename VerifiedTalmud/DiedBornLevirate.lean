import VerifiedTalmud.Catalog
/-! 10a:1. Six steps. Died, born, levirate, twice. -/
namespace Talmud.DiedBornLevirate
open Catalog

def words : List String := ["וסימניך", "מת", "נולד", "ויבם", "מת", "נולד", "ויבם"]

abbrev mnemonic2933 : List String := ["died","born","levirate","died","born","levirate"]

theorem textualCase  :
    ((words.drop 0).take 1 = ["וסימניך"]) ∧
    (mnemonic2933.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["מת", "נולד", "ויבם", "מת", "נולד", "ויבם"]) ∧
    (mnemonic2933.take 3 = ["died","born","levirate"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiedBornLevirate
