import VerifiedTalmud.Catalog
/-! 56a:4. Use true for geographic north and false for geographic south. Compare a mere opposition of the two labeled sides with their prescribed orientation. Read the last four words as the mnemonic for north and south in the baraita. -/
namespace Talmud.NorthAndSouthInSquaringTheCity
open Catalog

def words : List String := ["תנו", "רבנן", "בא", "לרבעה", "מרבעה", "בריבוע", "עולם", "נותן", "צפונה", "לצפון", "עולם", "ודרומה", "לדרום", "עולם", "וסימניך", "עגלה", "בצפון", "ועקרב", "בדרום"]

abbrev aligned (north south : Bool) := north && !south
abbrev opposite (north south : Bool) := north != south

theorem textualCase (n s : Bool) :
    ((words.drop 4).take 10 = ["מרבעה", "בריבוע", "עולם", "נותן", "צפונה", "לצפון", "עולם", "ודרומה", "לדרום", "עולם"]) ∧
    ((opposite n s = true ∧ aligned n s = false) ↔ n = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

theorem consequence  :
    ((words.drop 14).take 5 = ["וסימניך", "עגלה", "בצפון", "ועקרב", "בדרום"]) ∧
    (words.reverse.take 4 = ["בדרום","ועקרב","בצפון","עגלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NorthAndSouthInSquaringTheCity
