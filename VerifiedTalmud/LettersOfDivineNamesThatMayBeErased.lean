import VerifiedTalmud.Catalog
/-! 35b:4. Names coded 1 Elohim, 2 the Tetragrammaton, 3 Shaddai, 4 Adonai, 5 Tzevaot; the first two letters of Elohim and of the Tetragrammaton may not be erased. The first two letters of Shaddai, Adonai and Tzevaot may be erased. -/
namespace Talmud.LettersOfDivineNamesThatMayBeErased
open Catalog

def words : List String := ["ת\"ר", "כתב", "אלף", "למד", "מאלהים", "יה", "מיי'", "ה\"ז", "אינו", "נמחק", "שין", "דלת", "משדי", "אלף", "דלת", "מאדני", "צדי", "בית", "מצבאות", "ה\"ז", "נמחק"]

abbrev erasable (name : Nat) : Bool := decide (name ≥ 3)

theorem textualCase  :
    ((words.drop 2).take 8 = ["אלף", "למד", "מאלהים", "יה", "מיי'", "ה\"ז", "אינו", "נמחק"]) ∧
    (erasable 1 = false ∧ erasable 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 11 = ["שין", "דלת", "משדי", "אלף", "דלת", "מאדני", "צדי", "בית", "מצבאות", "ה\"ז", "נמחק"]) ∧
    (erasable 3 = true ∧ erasable 4 = true ∧ erasable 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LettersOfDivineNamesThatMayBeErased
