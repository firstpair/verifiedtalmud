import VerifiedTalmud.Catalog
/-! 77a:6. The answer is alef. “Let me sip a little water.” -/
namespace Talmud.WithAnAlef
open Catalog

def words : List String := ["חלב", "כדי", "גמיעה:", "איבעיא", "להו", "כדי", "גמיאה", "או", "כדי", "גמיעה", "א\"ר", "נחמן", "בר", "יצחק", "(בראשית", "כד,", "יז)", "הגמיאיני", "נא", "מעט", "מים", "מכדך"]

abbrev spelling3035 : String := "alef"

theorem textualCase  :
    ((words.drop 3).take 7 = ["איבעיא", "להו", "כדי", "גמיאה", "או", "כדי", "גמיעה"]) ∧
    (spelling3035 = "alef") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["הגמיאיני", "נא", "מעט", "מים", "מכדך"]) ∧
    (spelling3035 = "alef") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithAnAlef
