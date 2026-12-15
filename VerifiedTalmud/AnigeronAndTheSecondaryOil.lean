import VerifiedTalmud.Catalog
/-! 36a:1–2. Under the objection, anigeron is primary and the oil accompanies it. A blessing covers its own item and extends to the accompaniment when made on the primary item. -/
namespace Talmud.AnigeronAndTheSecondaryOil
open Catalog

def paragraph1 : List String := ["דכולהו", "שלקי"]
def paragraph2 : List String := ["א\"כ", "הוה", "ליה", "אניגרון", "עיקר", "ושמן", "טפל", "ותנן", "זה", "הכלל", "כל", "שהוא", "עיקר", "ועמו", "טפלה", "מברך", "על", "העיקר", "ופוטר", "את", "הטפלה"]

def words : List String := paragraph1 ++ paragraph2
inductive Food55 where | broth | oil deriving DecidableEq
open Food55
abbrev covers55 (primary blessed item : Food55) := blessed = primary ∨ blessed = item

theorem textualCase  :
    ((words.drop 2).take 7 = ["א\"כ", "הוה", "ליה", "אניגרון", "עיקר", "ושמן", "טפל"]) ∧
    (covers55 broth broth oil ∧ ¬ covers55 broth oil broth) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p b : Food55) :
    ((words.drop 17).take 6 = ["מברך", "על", "העיקר", "ופוטר", "את", "הטפלה"]) ∧
    ((covers55 p b broth ∧ covers55 p b oil) ↔ b = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.AnigeronAndTheSecondaryOil
