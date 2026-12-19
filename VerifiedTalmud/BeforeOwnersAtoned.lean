import VerifiedTalmud.Catalog
/-! 11a:1–2. Grazes until blemished. Asked. -/
namespace Talmud.BeforeOwnersAtoned
open Catalog

def paragraph1 : List String := ["ואם", "עד", "שלא", "כיפרו", "הבעלים", "תרעה", "עד", "שתסתאב", "ותמכר", "ויקחו", "בדמיה", "אחרת", "ועושה", "תמורה", "ומועלין", "בה"]
def paragraph2 : List String := ["גמ׳", "מאי", "שנא", "רישא", "דלא", "קא", "מיפלגי", "ומאי", "שנא", "סיפא", "דקא", "מיפלגי"]

def words : List String := paragraph1 ++ paragraph2
abbrev pasture3974 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואם", "עד", "שלא", "כיפרו", "הבעלים", "תרעה", "עד", "שתסתאב"]) ∧
    (pasture3974 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["מאי", "שנא", "רישא", "דלא", "קא", "מיפלגי"]) ∧
    (pasture3974 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeforeOwnersAtoned
