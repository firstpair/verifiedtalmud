import VerifiedTalmud.Catalog
/-! 29a:16. Parameterize both observation times without assuming an anatomical sequence. Compare Rabbi Yose with the view Abba Ḥanan reports from Rabbi Yehoshua. Test both positions at the two marker times. This concerns only the two named views. -/
namespace Talmud.HeadLandmarkReadings
open Catalog

def words : List String := ["ואיזהו", "כתקנו", "לחיים", "משיצא", "רוב", "ראשו", "ואיזהו", "רוב", "ראשו", "ר'", "יוסי", "אומר", "משיצאו", "צדעיו", "אבא", "חנן", "משום", "ר'", "יהושע", "אומר", "משיצא", "פדחתו", "וי\"א", "משיראו", "קרני", "ראשו"]

def reachedAt (speaker : Person) (temples forehead time : Nat) := if speaker = «rabbi-yose-b-chalafta» then temples ≤ time else forehead ≤ time

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 1 = ["יוסי"]) else
  if p = «abba-hanan» then decide ((words.drop 14).take 1 = ["אבא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 1 = ["יהושע"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-hanan» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 4 = ["יוסי", "אומר", "משיצאו", "צדעיו"] ∧
     (words.drop 14).take 8 = ["אבא", "חנן", "משום", "ר'", "יהושע", "אומר", "משיצא", "פדחתו"]) ∧
    ((¬ (reachedAt «rabbi-yose-b-chalafta» a b t ↔ reachedAt «rabbi-yehoshua-b-hananyah» a b t)) ↔ min a b ≤ t ∧ t < max a b) := by
  refine ⟨by decide, ?_⟩
  change (¬ (a ≤ t ↔ b ≤ t)) ↔ _
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-hanan» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 3 = ["ואיזהו", "רוב", "ראשו"]) ∧
    ((∀ t, reachedAt «rabbi-yose-b-chalafta» a b t ↔ reachedAt «rabbi-yehoshua-b-hananyah» a b t) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  change (∀ t, a ≤ t ↔ b ≤ t) ↔ a = b
  constructor
  · intro h
    have ha := h a
    have hb := h b
    omega
  · rintro rfl t
    rfl

end Talmud.HeadLandmarkReadings
