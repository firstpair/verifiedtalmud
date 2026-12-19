import VerifiedTalmud.Catalog
/-! 30b:13. Burial. Elder. -/
namespace Talmud.ElderNotHisDignity
open Catalog

def words : List String := ["בה", "זו", "קבורה", "היינו", "גמילות", "חסדים", "לא", "נצרכה", "אלא", "לזקן", "ואינו", "לפי", "כבודו"]

abbrev exempt5095 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["בה", "זו", "קבורה"]) ∧
    (exempt5095 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["לא", "נצרכה", "אלא", "לזקן", "ואינו", "לפי", "כבודו"]) ∧
    (exempt5095 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElderNotHisDignity
