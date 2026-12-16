import VerifiedTalmud.Catalog
/-! 109b:6. The alternative reading returns to Rabbi Yosei’s teaching in paragraph four. The tempting claim of credit for others’ deeds needs both instruction and actual performance by the students. Use personal commitment as a necessary condition on the proposed transfer. With that condition absent the transfer fails even when the students act. No conclusion about the reward for study itself follows. -/
namespace Talmud.TorahStudyAndTheActsOfStudents
open Catalog

def words : List String := ["ואיבעית", "אימא", "לעולם", "כדאמריתו", "מעיקרא", "כל", "האומר", "אין", "לו", "אלא", "תורה", "אין", "לו", "אלא", "תורה", "לא", "צריכא", "דקא", "מגמר", "לאחריני", "ואזלי", "ועבדי", "מהו", "דתימא", "אית", "ליה", "אגרא", "לדידיה", "קמ\"ל"]

abbrev proposed955 (taught performed : Bool) := taught && performed
abbrev credited955 (personal taught performed : Bool) := personal && proposed955 taught performed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 6 = ["כל", "האומר", "אין", "לו", "אלא", "תורה"]) else
  false

theorem textualCase (t p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 5 = ["דקא", "מגמר", "לאחריני", "ואזלי", "ועבדי"]) ∧
    (proposed955 t p = true ↔ t = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 7 = ["מהו", "דתימא", "אית", "ליה", "אגרא", "לדידיה", "קמ\"ל"]) ∧
    (credited955 false t p = false ∧ (proposed955 t p ≠ credited955 false t p ↔ t = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.TorahStudyAndTheActsOfStudents
