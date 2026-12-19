import VerifiedTalmud.Catalog
/-! 2a:1–2. Deaf, imbecile, minor. The flag says whether others watch. -/
namespace Talmud.AllMaySlaughter
open Catalog

def paragraph1 : List String := ["מתני׳", "הכל", "שוחטין", "ושחיטתן", "כשרה", "חוץ", "מחרש", "שוטה", "וקטן", "שמא", "יקלקלו", "את", "שחיטתן", "וכולן", "ששחטו", "ואחרים", "רואין", "אותן", "שחיטתן", "כשרה:"]
def paragraph2 : List String := ["גמ׳", "הכל", "שוחטין", "לכתחלה", "ושחיטתן", "כשרה", "דיעבד"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid4046 (observed : Bool) : Bool := observed

theorem textualCase  :
    ((words.drop 5).take 4 = ["חוץ", "מחרש", "שוטה", "וקטן"]) ∧
    (valid4046 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["ואחרים", "רואין", "אותן", "שחיטתן", "כשרה:"]) ∧
    (valid4046 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllMaySlaughter
