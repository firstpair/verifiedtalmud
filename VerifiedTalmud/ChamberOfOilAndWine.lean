import VerifiedTalmud.Catalog
/-! 16a:3. The northwest chamber was for lepers; Rabbi Eliezer ben Yaakov (cited by abbreviation and left unnamed) forgot the use of the southwest one, so three of four are known. Abba Shaul says wine and oil were kept in the southwest chamber, completing all four. -/
namespace Talmud.ChamberOfOilAndWine
open Catalog

def words : List String := ["צפונית", "מערבית", "היא", "היתה", "לשכת", "המצורעין", "מערבית", "דרומית", "אמר", "ר\"א", "בן", "יעקב", "שכחתי", "מה", "היתה", "משמשת", "אבא", "שאול", "אומר", "בה", "היו", "נותנין", "יין", "ושמן", "והיא", "היתה", "נקראת", "לשכת", "בית", "שמניא"]

abbrev knownUses (abbaShaul : Bool) : Nat := if abbaShaul then 4 else 3

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 16).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 0).take 6 = ["צפונית", "מערבית", "היא", "היתה", "לשכת", "המצורעין"]) ∧
    (knownUses false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 16).take 8 = ["אבא", "שאול", "אומר", "בה", "היו", "נותנין", "יין", "ושמן"]) ∧
    (knownUses true - knownUses false = 1 ∧ knownUses a ≤ 4) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ChamberOfOilAndWine
