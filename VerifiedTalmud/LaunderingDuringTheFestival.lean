import VerifiedTalmud.Catalog
/-! 14a:2–3. The flag says whether in a listed category. Asked. -/
namespace Talmud.LaunderingDuringTheFestival
open Catalog

def paragraph2 : List String := ["מטפחות", "הידים", "ומטפחות", "הספרים", "ומטפחות", "הספג", "הזבין", "והזבות", "והנדות", "והיולדות", "וכל", "העולין", "מטומאה", "לטהרה", "הרי", "אלו", "מותרין", "ושאר", "כל", "אדם", "אסורין:"]
def paragraph3 : List String := ["גמ׳", "ושאר", "כל", "אדם", "מאי", "טעמא", "אסורין"]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed3693 (exempted : Bool) : Bool := exempted

theorem textualCase  :
    ((words.drop 14).take 7 = ["הרי", "אלו", "מותרין", "ושאר", "כל", "אדם", "אסורין:"]) ∧
    (allowed3693 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["גמ׳", "ושאר", "כל", "אדם", "מאי", "טעמא", "אסורין"]) ∧
    (allowed3693 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaunderingDuringTheFestival
