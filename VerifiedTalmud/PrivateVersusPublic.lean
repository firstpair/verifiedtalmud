import VerifiedTalmud.Catalog
/-! 75a:1. Say. Private and public. -/
namespace Talmud.PrivateVersusPublic
open Catalog

def words : List String := ["ואם", "איתא", "לא", "לימא", "ליה", "הא", "בצנעה", "הא", "בפרהסיא"]

abbrev differs4465 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואם", "איתא", "לא", "לימא", "ליה"]) ∧
    (differs4465 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["הא", "בצנעה", "הא", "בפרהסיא"]) ∧
    (differs4465 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrivateVersusPublic
