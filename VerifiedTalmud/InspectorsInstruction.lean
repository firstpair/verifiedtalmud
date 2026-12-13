import VerifiedTalmud.Catalog
/-! 89a:9. Compare the teaching Shmuel sent Karna to deliver with the appointments described. -/
namespace Talmud.InspectorsInstruction
open Catalog

def words : List String := ["ת\"ר", "(לא)", "יהיה", "לך", "מלמד", "שמעמידין", "אגרדמין", "למדות", "ואין", "מעמידין", "אגרדמין", "לשערים", "דבי", "נשיאה", "אוקימו", "אגרדמין", "בין", "למדות", "בין", "לשערים", "א\"ל", "שמואל", "לקרנא", "פוק", "תני", "להו", "מעמידין", "אגרדמין", "למדות", "ואין", "מעמידין", "אגרדמין", "לשערים"]

def orderTo (p q : Person) := if (p,q) = («shmuel-(amora)»,«karna») then words.drop 26 else []
def comparison (p q : Person) (prices : Bool) := (p,q) = («shmuel-(amora)»,«karna») ∧ prices = false
theorem echoed : (orderTo «shmuel-(amora)» «karna»).drop 1 = (words.drop 6).take 6 ∧
    (words.drop 16).take 4 = ["בין","למדות","בין","לשערים"] := by decide
theorem disputed (price : Bool) : ¬ comparison «shmuel-(amora)» «karna» price ↔ price = true := by
  simp [comparison]
theorem sameObject : (orderTo «shmuel-(amora)» «karna»)[1]? = (orderTo «shmuel-(amora)» «karna»)[5]? ∧
    (orderTo «shmuel-(amora)» «karna»)[2]? ≠ (orderTo «shmuel-(amora)» «karna»)[6]? := by decide

end Talmud.InspectorsInstruction
