import VerifiedTalmud.Catalog
/-! 86b:19–20. Domain 0 is bills of divorce, 1 monetary documents. For documents, Rav does not follow him. Rabbi Elazar, the Tanna, is left unnamed: the plain name does not settle which Elazar. Rabbi Elazar made two rulings; Rav agrees with one (bills of divorce) and disagrees with the other. -/
namespace Talmud.RavAgreesWithRabbiElazarOnce
open Catalog

def paragraph19 : List String := ["ורב", "סבר", "בשטרות", "לא", "הא", "קתני", "וגובה", "מנכסים", "משועבדים"]
def paragraph20 : List String := ["רבי", "אלעזר", "תרתי", "אמר", "ורב", "סבר", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph19 ++ paragraph20
abbrev ravFollowsElazar (domain : Nat) : Bool := domain == 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["ורב", "סבר", "בשטרות", "לא"]) ∧
    (ravFollowsElazar 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 9).take 11 = ["רבי", "אלעזר", "תרתי", "אמר", "ורב", "סבר", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (ravFollowsElazar 0 = true ∧ ravFollowsElazar 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAgreesWithRabbiElazarOnce
