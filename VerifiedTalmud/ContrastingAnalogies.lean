import VerifiedTalmud.Catalog
import VerifiedTalmud.HeavenlyAnalogy
/-! 15a:4 and 15b:11. Compare two challenges without adopting either suggested difference. -/
namespace Talmud.ContrastingAnalogies
open Catalog

def words : List String := ["מנודה", "מהו", "בתשמיש", "המטה", "אמר", "רב", "יוסף", "ת\"ש", "כל", "אותן", "שנים", "שהיו", "ישראל", "במדבר", "מנודין", "היו", "ושימשו", "מטותיהן", "א\"ל", "אביי", "ודלמא", "מנודה", "לשמים", "שאני", "דקיל"]

def reply (a b : Person) := if (a,b) = («rav-yosef-b-chiyya»,«abaye») then words.drop 21 else []
theorem common : (reply «rav-yosef-b-chiyya» «abaye»).take 3 = (HeavenlyAnalogy.objection «rav-yosef-b-chiyya» «abaye»).take 3 ∧
    (reply «rav-yosef-b-chiyya» «abaye»).take 3 = ["מנודה","לשמים","שאני"] := by decide
theorem opposed : (reply «rav-yosef-b-chiyya» «abaye»).getLast? = some "דקיל" ∧
    (HeavenlyAnalogy.objection «rav-yosef-b-chiyya» «abaye»).getLast? = some "דחמיר" ∧
    reply «rav-yosef-b-chiyya» «abaye» ≠ HeavenlyAnalogy.objection «rav-yosef-b-chiyya» «abaye» := by decide

end Talmud.ContrastingAnalogies
