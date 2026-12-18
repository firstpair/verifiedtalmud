import VerifiedTalmud.Catalog
/-! 141a:15. The flag says whether the leper is concerned. No. -/
namespace Talmud.LeperAndTheNest
open Catalog

def words : List String := ["והאי", "מצורע", "כיון", "דכמה", "דלא", "מטהר", "אסור", "בתשמיש", "המטה", "דכתיב", "(ויקרא", "יד,", "ח)", "וישב", "מחוץ", "לאהלו", "שבעת", "ימים", "אהלו", "זו", "אשתו", "מכאן", "שאסור", "בתשמיש", "המטה", "מהו", "דתימא", "כיון", "דאסור", "בתשמיש", "המטה", "ליתי", "עשה", "דידיה", "ולידחי", "עשה", "דשלוח", "הקן", "קמ\"ל:"]

abbrev overrides2628 (leper : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 6).take 3 = ["אסור", "בתשמיש", "המטה"]) ∧
    (overrides2628 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 1 = ["קמ\"ל:"]) ∧
    (overrides2628 true = false ∧ overrides2628 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeperAndTheNest
