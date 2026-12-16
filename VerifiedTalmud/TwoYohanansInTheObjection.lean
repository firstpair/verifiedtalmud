import VerifiedTalmud.Catalog
/-! 111a:2. Rabbi Yoḥanan’s report challenges an inference from advanced age to impossibility. A single older person with restored capacity refutes that universal inference in the model. Rabbi Yoḥanan ben Beroka reads the command as addressed to both. The reply assumes inability to conceive in the two cases it offers. Compare the scope of the objection within the sugya. -/
namespace Talmud.TwoYohanansInTheObjection
open Catalog

def words : List String := ["והאמר", "ר'", "יוחנן", "הן", "הן", "החזירוני", "לנערותי", "אלא", "באשה", "ולר'", "יוחנן", "בן", "ברוקא", "דאמר", "על", "שניהם", "הוא", "אומר", "(בראשית", "א,", "כח)", "ויברך", "אותם", "אלהים", "ויאמר", "להם", "פרו", "ורבו", "מאי", "איכא", "למימר", "בזקינה", "אי", "נמי", "בעקרה:"]

abbrev blocked870 (applies possible : Bool) := applies && possible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 10).take 3 = ["יוחנן", "בן", "ברוקא"]) else
  false

theorem textualCase {α : Type} (old capable : α → Prop) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 0).take 7 = ["והאמר", "ר'", "יוחנן", "הן", "הן", "החזירוני", "לנערותי"]) ∧
    ((∃ x, old x ∧ capable x) → ¬ (∀ x, old x → ¬ capable x)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, ho, hc⟩ h
  exact h x ho hc

theorem consequence (possible : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 9).take 9 = ["ולר'", "יוחנן", "בן", "ברוקא", "דאמר", "על", "שניהם", "הוא", "אומר"] ∧
     (words.drop 31).take 4 = ["בזקינה", "אי", "נמי", "בעקרה:"]) ∧
    (blocked870 false possible ≠ blocked870 true possible ↔ possible = true) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> decide

end Talmud.TwoYohanansInTheObjection
