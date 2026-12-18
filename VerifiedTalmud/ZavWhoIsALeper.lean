import VerifiedTalmud.Catalog
/-! 35a:1. The flag says whether the zav is also a leper. A zav who is a leper. -/
namespace Talmud.ZavWhoIsALeper
open Catalog

def words : List String := ["לאחרים", "גורם", "טומאה", "לעצמו", "לא", "כל", "שכן", "אלא", "פשיטא", "בזב", "מצורע"]

abbrev needed3024 (leper : Bool) : Bool := leper

theorem textualCase  :
    ((words.drop 0).take 7 = ["לאחרים", "גורם", "טומאה", "לעצמו", "לא", "כל", "שכן"]) ∧
    (needed3024 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["אלא", "פשיטא", "בזב", "מצורע"]) ∧
    (needed3024 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavWhoIsALeper
