import VerifiedTalmud.Catalog
/-! 28b:4–5. The first flag marks a synagogue built on condition, the second frivolous conduct such as calculating accounts. Even on condition, frivolity is forbidden. The first flag marks calculations in the synagogue, the second an unattended corpse. Rav Asi means they will eventually lodge an unattended corpse (met mitzva) there overnight, not just any corpse. -/
namespace Talmud.CalculationsInTheSynagogue
open Catalog

def paragraph4 : List String := ["א\"ר", "אסי", "בתי", "כנסיות", "שבבבל", "על", "תנאי", "הן", "עשויין", "ואעפ\"כ", "אין", "נוהגין", "בהן", "קלות", "ראש", "ומאי", "ניהו", "חשבונות"]
def paragraph5 : List String := ["אמר", "רב", "אסי", "בהכ\"נ", "שמחשבין", "בו", "חשבונות", "מלינין", "בו", "את", "המת", "מלינין", "סלקא", "דעתך", "לא", "סגי", "דלאו", "הכי", "אלא", "לסוף", "שילינו", "בו", "מת", "מצוה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev permittedUse (onCondition frivolous : Bool) : Bool := onCondition && !frivolous
abbrev lodgeDead (accounts metMitzva : Bool) : Bool := accounts && metMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 2 = ["א\"ר", "אסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 9).take 6 = ["ואעפ\"כ", "אין", "נוהגין", "בהן", "קלות", "ראש"]) ∧
    (permittedUse c true = false ∧ permittedUse true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 36).take 5 = ["אלא", "לסוף", "שילינו", "בו", "מת"]) ∧
    (lodgeDead true true = true ∧ lodgeDead true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CalculationsInTheSynagogue
