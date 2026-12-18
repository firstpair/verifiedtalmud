import VerifiedTalmud.Catalog
/-! 63a:16. A mnemonic of four letters. Elazar, Reish Lakish and their students. -/
namespace Talmud.MnemonicZarot
open Catalog

def words : List String := ["סימן", "זרות:"]

abbrev letters2568 : List Char := ['z','r','v','t']

theorem textualCase  :
    ((words.drop 0).take 1 = ["סימן"]) ∧
    (letters2568.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["זרות:"]) ∧
    (letters2568.head? = some 'z') := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicZarot
