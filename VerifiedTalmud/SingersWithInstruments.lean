import VerifiedTalmud.Catalog
/-! 51a:15. Together. With instruments. -/
namespace Talmud.SingersWithInstruments
open Catalog

def words : List String := ["ואידך", "נמי", "הא", "כתיב", "ויהי", "כאחד", "למחצצרים", "ולמשוררים", "הכי", "קאמר", "משוררים", "דומיא", "דמחצצרים", "מה", "מחצצרים", "בכלי", "אף", "משוררים", "בכלי:"]

abbrev instruments4138 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["ויהי", "כאחד", "למחצצרים", "ולמשוררים"]) ∧
    (instruments4138 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["מה", "מחצצרים", "בכלי", "אף", "משוררים", "בכלי:"]) ∧
    (instruments4138 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SingersWithInstruments
