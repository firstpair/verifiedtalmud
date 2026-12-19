import VerifiedTalmud.Catalog
/-! 61a:4–5. Two thousand. City end. -/
namespace Talmud.MeasurerGetsTwoThousand
open Catalog

def paragraph4 : List String := ["ולא", "והתנן", "ולמודד", "שאמרו", "נותנין", "לו", "אלפים", "אמה", "שאפילו", "סוף", "מדתו", "כלה", "במערה"]
def paragraph5 : List String := ["סוף", "העיר", "איצטריכא", "ליה", "דלא", "תנן"]

def words : List String := paragraph4 ++ paragraph5
abbrev cubits4782 : Nat := 2000

theorem textualCase  :
    ((words.drop 2).take 6 = ["ולמודד", "שאמרו", "נותנין", "לו", "אלפים", "אמה"]) ∧
    (cubits4782 = 2000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["סוף", "העיר", "איצטריכא", "ליה"]) ∧
    (cubits4782 = 2000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasurerGetsTwoThousand
