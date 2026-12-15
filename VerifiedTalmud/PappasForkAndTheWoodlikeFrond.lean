import VerifiedTalmud.Catalog
/-! 32a:1. Restrict to hardening and the specified split. A merely woodlike appearance leaves the frond fit on these grounds. The split flag denotes a forked division. That defect suffices regardless of appearance. -/
namespace Talmud.PappasForkAndTheWoodlikeFrond
open Catalog

def words : List String := ["קווץ", "סדוק", "עקום", "דומה", "למגל", "פסול", "חרות", "פסול", "דומה", "לחרות", "כשר", "אמר", "רב", "פפא", "דעביד", "כהימנק"]

abbrev defective (hardened forked _resemblesWood : Bool) := hardened || forked

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 12).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 5 = ["חרות", "פסול", "דומה", "לחרות", "כשר"]) ∧
    (defective false false true = false ∧ defective true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 1 = ["סדוק"] ∧
     (words.drop 11).take 5 = ["אמר", "רב", "פפא", "דעביד", "כהימנק"]) ∧
    (defective h true w = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

end Talmud.PappasForkAndTheWoodlikeFrond
