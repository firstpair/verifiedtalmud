import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 55b:7–8. Assign dates to the theft, consecration and a shearing or birth. Include events at the start itself. Compare the two proposed effective dates, without deciding ownership outside this question. Assume the theft does not follow the consecration. If the dates differ, the earlier time itself witnesses a difference between the two tests. -/
namespace Talmud.RavaConsecrationInterval
open Catalog

def paragraph7 : List String := ["אמר", "רב", "שיזבי", "כרת", "מדבריהם", "אחיכו", "עליה", "כרת", "מדבריהם", "מי", "איכא", "אמר", "להו", "רבא", "גברא", "רבה", "אמר", "מילתא", "לא", "תחוכו", "עלה", "כרת", "שעל", "ידי", "דבריהן", "באתה", "לו", "אוקמוה", "רבנן", "ברשותיה", "כי", "היכי", "דליחייב", "עלה"]
def paragraph8 : List String := ["אמר", "רבא", "הא", "וודאי", "קא", "מיבעיא", "לי", "כי", "אוקמוה", "רבנן", "ברשותיה", "משעת", "גניבה", "או", "משעת", "הקדישה", "למאי", "נפקא", "מינה", "לגיזותיה", "וולדותיה", "מאי", "הדר", "אמר", "רבא", "מסתברא", "משעת", "הקדישה", "שלא", "יהא", "חוטא", "נשכר:"]

def words : List String := paragraph7 ++ paragraph8
def included (start event : Nat) := start ≤ event

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((paragraph7.drop 0).take 4 = ["אמר", "רב", "שיזבי", "כרת"]) else
  false

theorem textualCase (theft consecration e : Nat) :
    (participant «rav-sheizvi» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 45).take 5 = ["משעת", "גניבה", "או", "משעת", "הקדישה"] ∧
     (words.drop 53).take 2 = ["לגיזותיה", "וולדותיה"]) ∧
    ((included theft e ∧ ¬ included consecration e) ↔ theft ≤ e ∧ e < consecration)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold included
  omega

theorem consequence (a b : Nat) :
    (participant «rav-sheizvi» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 56).take 6 = ["הדר", "אמר", "רבא", "מסתברא", "משעת", "הקדישה"] ∧
     (words.drop 62).take 4 = ["שלא", "יהא", "חוטא", "נשכר:"]) ∧
    (a ≤ b → ((∀ e, included a e ↔ included b e) ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro hab
  constructor
  · intro h
    have hb := (h a).mp (Nat.le_refl a)
    exact Nat.le_antisymm hab hb
  · rintro rfl e
    exact Iff.rfl

end Talmud.RavaConsecrationInterval
