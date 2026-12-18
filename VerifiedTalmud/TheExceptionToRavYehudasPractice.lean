import VerifiedTalmud.Catalog
import VerifiedTalmud.MissingFirstDrop
/-! 20b:10. Rav Yehuda distinguishes this examination from the preceding missing-drop case. Use the earlier disjunction model as a comparison. A later observation that independently suffices removes dependence on the first. The words describe willingness to examine. Even with the first term fixed as false, the formal comparison allows either result when the later observation varies. This is an illustration of the text. -/
namespace Talmud.TheExceptionToRavYehudasPractice
open Catalog

def words : List String := ["בין", "טמאה", "לטהורה", "ודאי", "חזינא"]

abbrev observed1692 := Talmud.MissingFirstDrop.observed «rav-yehudah-b-yechezkel»
abbrev determinate1692 (l : Prop) := ∀ f g x y, observed1692 f l x → observed1692 g l y → (x ↔ y)
def inPassage (p : Person) : Bool := [«rav-yehudah-b-yechezkel»].contains p

theorem textualCase (l : Prop) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["בין", "טמאה", "לטהורה", "ודאי", "חזינא"]) ∧
    (determinate1692 l ↔ l) := by
  refine ⟨by decide, ?_⟩
  unfold determinate1692 observed1692 Talmud.MissingFirstDrop.observed
  constructor
  · intro h
    exact (h True False True l (by simp) (by simp)).mp trivial
  · intro h
    simp [h]
    grind

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 2 = ["ודאי", "חזינא"]) ∧
    (observed1692 False True True ∧ observed1692 False False False) := by
  refine ⟨by decide, ?_⟩
  simp [observed1692,Talmud.MissingFirstDrop.observed]

end Talmud.TheExceptionToRavYehudasPractice
