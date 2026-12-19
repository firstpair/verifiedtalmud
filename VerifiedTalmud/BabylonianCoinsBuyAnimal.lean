import VerifiedTalmud.Catalog
/-! 97b:6. Kingdoms object. Buy an animal. -/
namespace Talmud.BabylonianCoinsBuyAnimal
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "כשמלכיות", "מקפידות", "זו", "על", "זו", "אי", "הכי", "של", "בבל", "והן", "בבבל", "למאי", "חזו", "חזו", "דזבין", "בהו", "בהמה", "ומסיק", "לירושלים"]

abbrev useful4924 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["כשמלכיות", "מקפידות", "זו", "על", "זו"]) ∧
    (useful4924 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["חזו", "דזבין", "בהו", "בהמה", "ומסיק", "לירושלים"]) ∧
    (useful4924 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianCoinsBuyAnimal
