import VerifiedTalmud.Catalog
/-! 34a:11. Compare only the positions as reported before the challenge. OtherGround represents an independent sufficient ground and inferred the exclusion drawn from a positive command. The hypothetical independent ground is held fixed. The inference alone cannot produce a shared positive judgment. -/
namespace Talmud.LakishPositiveInference
open Catalog

def words : List String := ["איתמר", "המעלה", "אברי", "בהמה", "טמאה", "ע\"ג", "המזבח", "ריש", "לקיש", "אמר", "לוקה", "רבי", "יוחנן", "אמר", "אינו", "לוקה", "ריש", "לקיש", "אמר", "לוקה", "טהורה", "אין", "טמאה", "לא", "ולאו", "הבא", "מכלל", "עשה", "לוקין", "עליו", "ורבי", "יוחנן", "אמר", "אין", "לוקין", "עליו", "לאו", "הבא", "מכלל", "עשה", "אין", "לוקין", "עליו"]

abbrev sanction (speaker : Person) (inferred otherGround : Bool) := otherGround || (inferred && decide (speaker = «rabbi-shimon-b-lakish»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  false

theorem textualCase (i g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 9 = ["ריש", "לקיש", "אמר", "לוקה", "רבי", "יוחנן", "אמר", "אינו", "לוקה"]) ∧
    (sanction «rabbi-shimon-b-lakish» i g ≠ sanction «rabbi-yochanan-b-napacha» i g ↔ i = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

theorem consequence (i g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 6 = ["ולאו", "הבא", "מכלל", "עשה", "לוקין", "עליו"] ∧
     (words.drop 36).take 7 = ["לאו", "הבא", "מכלל", "עשה", "אין", "לוקין", "עליו"]) ∧
    ((sanction «rabbi-shimon-b-lakish» i g && sanction «rabbi-yochanan-b-napacha» i g) = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

end Talmud.LakishPositiveInference
