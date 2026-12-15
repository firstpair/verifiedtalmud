import VerifiedTalmud.Catalog
/-! 82a:15–16. “et besaro” adds what is subordinate to the flesh, the hair; the flags mark flesh and hair free of interposition. Torah law requires inspecting the hair; the ordinance adds combing: two duties in all. -/
namespace Talmud.CombBeforeImmersing
open Catalog

def paragraph15 : List String := ["דתניא", "(ויקרא", "יד,", "ט)", "ורחץ", "את", "בשרו", "במים", "שלא", "יהא", "דבר", "חוצץ", "בין", "בשרו", "למים", "את", "בשרו", "את", "הטפל", "לבשרו", "ומאי", "ניהו", "שער"]
def paragraph16 : List String := ["אמרי", "דאורייתא", "לעיוני", "דלמא", "מיקטר", "אי", "נמי", "מאוס", "מידי", "משום", "חציצה"]

def words : List String := paragraph15 ++ paragraph16
abbrev valid (fleshClear hairClear : Bool) : Bool := fleshClear && hairClear
abbrev duties (torahInspects ezraCombs : Bool) : Nat := (if torahInspects then 1 else 0) + (if ezraCombs then 1 else 0)

theorem textualCase (f h : Bool) :
    ((words.drop 15).take 8 = ["את", "בשרו", "את", "הטפל", "לבשרו", "ומאי", "ניהו", "שער"]) ∧
    (valid f h = true ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence  :
    ((words.drop 23).take 3 = ["אמרי", "דאורייתא", "לעיוני"]) ∧
    (duties true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CombBeforeImmersing
