import VerifiedTalmud.Catalog
/-! 29b:1–2. Proclaimed. Sowing time. -/
namespace Talmud.ProclaimingDiverseKinds
open Catalog

def paragraph1 : List String := ["ועל", "הכלאים"]
def paragraph2 : List String := ["בשלמא", "על", "הכלאים", "דזמן", "זריעה", "היא", "אלא", "על", "השקלים", "מנלן"]

def words : List String := paragraph1 ++ paragraph2
abbrev sowingTime3748 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ועל", "הכלאים"]) ∧
    (sowingTime3748 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["בשלמא", "על", "הכלאים", "דזמן", "זריעה", "היא"]) ∧
    (sowingTime3748 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProclaimingDiverseKinds
