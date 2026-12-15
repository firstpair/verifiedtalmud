import VerifiedTalmud.Catalog
/-! 81b:6. The first rests on mixing for the corners and the second on a meaningful repetition. Test only these two avenues. Vary each premise independently. Availability means only that the particular objection no longer blocks that route. -/
namespace Talmud.WhyTwoBloodDerivationsFailIndependently
open Catalog

def words : List String := ["והני", "תנאי", "מולקח", "מדם", "הפר", "ומדם", "השעיר", "לא", "ילפי", "קסברי", "אין", "מערבין", "לקרנות", "מדם", "דם", "לא", "יליף", "דם", "דם", "לא", "משמע", "להו"]

abbrev available (mix repeatSignificant : Bool) := mix || repeatSignificant

theorem textualCase  :
    ((words.drop 10).take 3 = ["אין", "מערבין", "לקרנות"] ∧
     (words.drop 17).take 5 = ["דם", "דם", "לא", "משמע", "להו"]) ∧
    (available false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m r : Bool) :
    ((words.drop 3).take 6 = ["מדם", "הפר", "ומדם", "השעיר", "לא", "ילפי"] ∧
     (words.drop 13).take 4 = ["מדם", "דם", "לא", "יליף"]) ∧
    (available m false = m ∧ available false r = r) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.WhyTwoBloodDerivationsFailIndependently
