import VerifiedTalmud.Catalog
/-! 28b:7. The question concerns dough actually leavened through another substance. On this reading the prohibition depends on leavening by either route. Swapping routes preserves coverage. -/
namespace Talmud.YehudahOnExternalLeavening
open Catalog

def words : List String := ["ור'", "יהודה", "מחמת", "דבר", "אחר", "מנא", "לי'", "מדאפקיה", "רחמנא", "בלשון", "מחמצת"]

abbrev covered (selfRaised externallyRaised : Bool) := selfRaised || externallyRaised

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 5 = ["מחמת", "דבר", "אחר", "מנא", "לי'"]) ∧
    (covered s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["מדאפקיה", "רחמנא", "בלשון", "מחמצת"]) ∧
    (covered s e = covered e s ∧ covered false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.YehudahOnExternalLeavening
