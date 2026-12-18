import VerifiedTalmud.Catalog
/-! 142a:2. The flag says whether it is for purifying a leper. A fortiori greater reward. -/
namespace Talmud.EvenToPurifyTheLeper
open Catalog

def words : List String := ["מתני׳", "לא", "יטול", "אדם", "אם", "על", "בנים", "אפי'", "לטהר", "את", "המצורע", "ומה", "אם", "מצוה", "קלה", "שהיא", "כאיסר", "אמרה", "תורה", "(דברים", "כב,", "ז)", "למען", "ייטב", "לך", "והארכת", "ימים", "ק\"ו", "על", "מצות", "חמורות", "שבתורה:"]

abbrev mayTake2668 (forLeper : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 1).take 10 = ["לא", "יטול", "אדם", "אם", "על", "בנים", "אפי'", "לטהר", "את", "המצורע"]) ∧
    (mayTake2668 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["ק\"ו", "על", "מצות", "חמורות", "שבתורה:"]) ∧
    (mayTake2668 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenToPurifyTheLeper
