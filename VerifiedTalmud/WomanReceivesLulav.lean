import VerifiedTalmud.Catalog
/-! 42a:9. Asked. May receive. -/
namespace Talmud.WomanReceivesLulav
open Catalog

def words : List String := ["גמ׳", "פשיטא", "מהו", "דתימא", "הואיל", "ואשה", "לאו", "בת", "חיובא", "היא", "אימא", "לא", "תקבל", "קא", "משמע", "לן:"]

abbrev receives4971 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 6 = ["הואיל", "ואשה", "לאו", "בת", "חיובא", "היא"]) ∧
    (receives4971 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["אימא", "לא", "תקבל", "קא", "משמע", "לן:"]) ∧
    (receives4971 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomanReceivesLulav
