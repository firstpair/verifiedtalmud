import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoOccasionsForThePriestlyAddress
/-! 42b:1. Continue the question at 42a:16. The instruction to return belongs to the first address at the border. The question then moves to the second address. Count the four distinct negative clauses in the quoted verse. The teaching gives a corresponding count without explicitly pairing the clauses one by one. -/
namespace Talmud.TheTwoPartsOfTheAddress
open Catalog

def words : List String := ["שמעו", "דברי", "מערכי", "המלחמה", "וחזרו", "במלחמה", "מה", "הוא", "אומר", "אל", "ירך", "לבבכם", "אל", "תיראו", "ואל", "תחפזו", "ואל", "תערצו", "כנגד", "ארבעה", "דברים", "שעובדי", "כוכבים", "עושין", "מגיפין", "ומריעין", "צווחין", "ורומסין"]

abbrev places1740 := Talmud.TwoOccasionsForThePriestlyAddress.occasions364
abbrev warnings1740 := ["אל ירך לבבכם","אל תיראו","ואל תחפזו","ואל תערצו"]

theorem textualCase  :
    ((words.drop 0).take 5 = ["שמעו", "דברי", "מערכי", "המלחמה", "וחזרו"] ∧
     (words.drop 5).take 4 = ["במלחמה", "מה", "הוא", "אומר"]) ∧
    (places1740[0]? = some "border" ∧ places1740[1]? = some "battlefield") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 9 = ["אל", "ירך", "לבבכם", "אל", "תיראו", "ואל", "תחפזו", "ואל", "תערצו"] ∧
     (words.drop 18).take 3 = ["כנגד", "ארבעה", "דברים"]) ∧
    (warnings1740.length = 4 ∧ warnings1740.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoPartsOfTheAddress
