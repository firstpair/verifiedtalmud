import VerifiedTalmud.Catalog
/-! 67a:3. Vinegar in hot beans and vinegar heated with beans. -/
namespace Talmud.BeansTemperature
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "שנפל", "לתוך", "גריסין", "רותחין", "אבל", "נפל", "לתוך", "גריסין", "צוננין", "והרתיחן", "נעשה", "כמי", "שהשביח", "ולבסוף", "פגם", "ואסור"]

def improves (a b : Person) (initialHot : Bool) : List Bool :=
  if (a,b) = («rav-yehudah-b-yechezkel»,«shmuel-(amora)») then if initialHot then [false] else [true,false] else []
theorem endings (h : Bool) : (improves «rav-yehudah-b-yechezkel» «shmuel-(amora)» h).getLast? = some false ∧
    (words.drop 20) = ["שהשביח","ולבסוף","פגם","ואסור"] := by cases h <;> decide
theorem difference (h : Bool) : true ∈ improves «rav-yehudah-b-yechezkel» «shmuel-(amora)» h ↔ h = false := by cases h <;> decide

end Talmud.BeansTemperature
