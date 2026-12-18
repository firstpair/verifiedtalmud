import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 56b:9. Yehoshua ben Petter Rosh presents the rule, Meir objects.
MODEL: Corpse impurity only. Meir supplies a lower bound when the creeping-animal analogy is accepted, not an unrestricted converse.
-/
namespace Talmud.EntryObjection
open Catalog

def fits (v : Person) (shaves analogy liable : Prop) :=
  (v = «rabbi-yehoshua-b-petter-rosh» → (liable ↔ shaves)) ∧
  (v = «rabbi-meir» → analogy → liable)

def attribution9 : List String := ["גמ׳", "ורבי", "אליעזר", "משום", "רבי", "יהושע", "גמר", "לה", "והא", "משום", "רבי", "יהושע", "בר", "ממל", "גמר", "לה", "דתניא", "אמר", "רבי", "אליעזר", "כשהלכתי", "לערדסקיא", "מצאתי", "את", "ר'", "יהושע", "בן", "פתר", "ראש", "שהיה", "יושב", "ודן", "לפני", "ר\"מ", "בהלכה", "כל", "טומאה", "מן", "המת", "שהנזיר", "מגלח", "עליה", "חייבין", "עליה", "משום", "ביאת", "מקדש", "וכל", "טומאה", "מן", "המת", "שאין", "הנזיר", "מגלח", "עליה", "אין", "חייבין", "עליה", "משום", "ביאת", "מקדש", "אמר", "לו", "אל", "תהא", "זו", "קלה", "משרץ"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution9.drop 17).take 3 = ["אמר", "רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution9.drop 3).take 4 = ["משום", "רבי", "יהושע", "גמר"]) else
  if p = «yehoshua-bar-memel» then decide ((attribution9.drop 10).take 4 = ["רבי", "יהושע", "בר", "ממל"]) else
  false

theorem compatible (s a : Prop) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «yehoshua-bar-memel» = true) ∧
    ((∃ l, fits «rabbi-yehoshua-b-petter-rosh» s a l ∧ fits «rabbi-meir» s a l) ↔
    (a → s)) := by
  refine ⟨by decide, ?_⟩
  simp [fits, «rabbi-yehoshua-b-petter-rosh», «rabbi-meir»]
  exact ⟨fun ⟨_,h,k⟩ x => h.mp (k x), fun h => ⟨s,Iff.rfl,h⟩⟩

theorem opposed (l : Prop) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «yehoshua-bar-memel» = true) ∧
    (fits «rabbi-yehoshua-b-petter-rosh» False True l ↔ ¬fits «rabbi-meir» False True l) := by
  refine ⟨by decide, ?_⟩
  simp [fits, «rabbi-yehoshua-b-petter-rosh», «rabbi-meir»]

end Talmud.EntryObjection
