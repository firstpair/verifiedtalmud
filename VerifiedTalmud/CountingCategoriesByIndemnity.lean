import VerifiedTalmud.Catalog
/-! 4b:8–11. Count ordinary damage plus four additional heads for personal injury caused by a person. Only the categories in this comparison are considered. For damage to property add a second coordinate for direct action. Equal indemnity counts need not imply identical causes. -/
namespace Talmud.CountingCategoriesByIndemnity
open Catalog

def paragraph8 : List String := ["אי", "הכי", "שור", "נמי", "ליתני", "תרי", "גווני", "שור", "ליתני", "שור", "דאזיק", "שור", "וליתני", "שור", "דאזיק", "אדם"]
def paragraph9 : List String := ["האי", "מאי", "בשלמא", "אדם", "דאזיק", "שור", "נזק", "הוא", "דמשלם", "אדם", "דאזיק", "אדם", "משלם", "ארבעה", "דברים", "אלא", "שור", "מה", "לי", "שור", "דאזיק", "שור", "מה", "לי", "שור", "דאזיק", "אדם", "אידי", "ואידי", "נזק", "הוא", "דמשלם"]
def paragraph10 : List String := ["והא", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר", "דאדם", "דאזיק", "שור", "הוא", "וקתני"]
def paragraph11 : List String := ["תני", "הזיקא", "דבידים", "וקתני", "הזיקא", "דממילא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev heads (humanAgent humanVictim : Bool) : Nat := if humanAgent && humanVictim then 1 + 4 else 1
abbrev category (direct : Bool) := (heads true false,direct)

theorem textualCase (a : Bool) :
    ((words.drop 9).take 7 = ["שור", "דאזיק", "שור", "וליתני", "שור", "דאזיק", "אדם"] ∧
     (words.drop 25).take 6 = ["אדם", "דאזיק", "אדם", "משלם", "ארבעה", "דברים"] ∧
     (words.drop 43).take 5 = ["אידי", "ואידי", "נזק", "הוא", "דמשלם"]) ∧
    (heads a true ≠ heads a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 48).take 7 = ["והא", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר"] ∧
     (words.drop 60).take 6 = ["תני", "הזיקא", "דבידים", "וקתני", "הזיקא", "דממילא"]) ∧
    ((category true).1 = (category false).1 ∧ category true ≠ category false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingCategoriesByIndemnity
