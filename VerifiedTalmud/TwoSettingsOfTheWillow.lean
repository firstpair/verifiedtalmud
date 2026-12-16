import VerifiedTalmud.Catalog
/-! 44b:1. The aligned continuation identifies Rabbi Yoḥanan. The Temple willow practice is assigned to the Sinaitic tradition, the outlying practice to the prophets. No single location-independent answer can give both assignments within this reconciliation. -/
namespace Talmud.TwoSettingsOfTheWillow
open Catalog

def words : List String := ["כאן", "במקדש", "כאן", "בגבולין"]

inductive Origin916 where | sinai | prophets deriving DecidableEq
abbrev source916 (temple : Bool) := if temple then Origin916.sinai else Origin916.prophets

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["כאן", "במקדש"]) else
  false

theorem textualCase (temple : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["כאן", "במקדש", "כאן", "בגבולין"]) ∧
    (source916 temple = .sinai ↔ temple = true) := by
  refine ⟨by decide, ?_⟩
  cases temple <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["כאן", "במקדש", "כאן", "בגבולין"]) ∧
    (¬ ∃ s, s = source916 true ∧ s = source916 false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨s,h,k⟩
  have he : Origin916.sinai = Origin916.prophets := h.symm.trans k
  cases he

end Talmud.TwoSettingsOfTheWillow
