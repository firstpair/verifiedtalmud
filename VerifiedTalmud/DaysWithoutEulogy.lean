import VerifiedTalmud.Catalog
/-! 17b:9. The flag says whether it is the day before. From the first of Nisan to the eighth. -/
namespace Talmud.DaysWithoutEulogy
open Catalog

def words : List String := ["כל", "הכתוב", "במגילת", "תענית", "דלא", "למיספד", "לפניו", "אסור", "לאחריו", "מותר:", "תנו", "רבנן", "אלין", "יומיא", "דלא", "להתענאה", "בהון", "ומקצתהון", "דלא", "למיספד", "בהון", "מריש", "ירחא", "דניסן", "ועד", "תמניא", "ביה", "איתוקם", "תמידא", "דלא", "למיספד", "בהון", "מתמניא", "ביה", "עד", "סוף", "מועדא", "איתותב", "חגא", "דשבועיא", "דלא", "למיספד", "בהון"]

abbrev forbidden2793 (dayBefore : Bool) : Bool := dayBefore

theorem textualCase  :
    ((words.drop 4).take 6 = ["דלא", "למיספד", "לפניו", "אסור", "לאחריו", "מותר:"]) ∧
    (forbidden2793 true = true ∧ forbidden2793 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 8 = ["מריש", "ירחא", "דניסן", "ועד", "תמניא", "ביה", "איתוקם", "תמידא"]) ∧
    (forbidden2793 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaysWithoutEulogy
