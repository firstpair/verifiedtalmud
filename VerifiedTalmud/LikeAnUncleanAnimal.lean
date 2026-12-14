import VerifiedTalmud.Catalog
/-! 17a:16–17. The first flag marks an animal whose kind includes fit animals, the second one that may not be eaten. A blemished animal has fit animals of its kind and may be eaten. Like an unclean animal, a tereifa may not be eaten, which a blemished animal may. -/
namespace Talmud.LikeAnUncleanAnimal
open Catalog

def paragraph16 : List String := ["אלא", "אמר", "רבא", "כבהמה", "[טמאה]", "מה", "בהמה", "טמאה", "דליכא", "במינה", "אף", "כל", "דליכא", "במינה", "לאפוקי", "בעל", "מום", "דהא", "איכא", "במינה"]
def paragraph17 : List String := ["מאי", "אמרת", "טרפה", "איכא", "במינה", "לא", "דמיא", "לבעל", "מום", "בהמה", "טמאה", "אסורה", "באכילה", "וטרפה", "אסורה", "באכילה", "לאפוקי", "בעל", "מום", "דמותר", "באכילה"]

def words : List String := paragraph16 ++ paragraph17
abbrev likeUnclean (hasKindThatIsFit forbiddenToEat : Bool) : Bool := !hasKindThatIsFit || forbiddenToEat

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "כבהמה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["לאפוקי", "בעל", "מום", "דהא", "איכא", "במינה"]) ∧
    (likeUnclean true false = false ∧ likeUnclean false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 29).take 7 = ["בהמה", "טמאה", "אסורה", "באכילה", "וטרפה", "אסורה", "באכילה"]) ∧
    (likeUnclean k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.LikeAnUncleanAnimal
