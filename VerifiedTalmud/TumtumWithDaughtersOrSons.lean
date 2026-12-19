import VerifiedTalmud.Catalog
/-! 140b:4. The flag says whether much. With males. -/
namespace Talmud.TumtumWithDaughtersOrSons
open Catalog

def words : List String := ["מתני׳", "הניח", "בנים", "ובנות", "וטומטום", "בזמן", "שהנכסים", "מרובין", "הזכרים", "דוחין", "אותו", "אצל", "נקבות", "נכסים", "מועטין", "הנקבות", "דוחות", "אותו", "אצל", "זכרים"]

abbrev withFemales4164 (much : Bool) : Bool := much

theorem textualCase  :
    ((words.drop 5).take 8 = ["בזמן", "שהנכסים", "מרובין", "הזכרים", "דוחין", "אותו", "אצל", "נקבות"]) ∧
    (withFemales4164 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["נכסים", "מועטין", "הנקבות", "דוחות", "אותו", "אצל", "זכרים"]) ∧
    (withFemales4164 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TumtumWithDaughtersOrSons
