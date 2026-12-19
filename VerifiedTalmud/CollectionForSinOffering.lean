import VerifiedTalmud.Catalog
/-! 8a:1–2. For its name. For its name. -/
namespace Talmud.CollectionForSinOffering
open Catalog

def paragraph1 : List String := ["(ויקרא", "ד,", "כה)", "ולקח", "הכהן", "מדם", "החטאת", "שתהא", "קבלה", "לשם", "חטאת"]
def paragraph2 : List String := ["ואשכחן", "שחיטה", "וקבלה", "זריקה", "מנלן", "דאמר", "קרא", "(ויקרא", "ד,", "כו)", "וכפר", "עליו", "הכהן", "מחטאתו", "שתהא", "כפרה", "לשם", "חטאת"]

def words : List String := paragraph1 ++ paragraph2
abbrev forName4580 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 4 = ["שתהא", "קבלה", "לשם", "חטאת"]) ∧
    (forName4580 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 4 = ["שתהא", "כפרה", "לשם", "חטאת"]) ∧
    (forName4580 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectionForSinOffering
