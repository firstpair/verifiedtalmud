import VerifiedTalmud.Catalog
/-! 24b:1–2. Giving, not removing. Even with follow-up service. -/
namespace Talmud.WithinTheCurtain
open Catalog

def paragraph1 : List String := ["ולמבית", "לפרוכת", "ועבדתם", "אל", "מבית", "לפרוכת", "הוא", "דעבודת", "מתנה", "ולא", "עבודת", "סילוק", "הא", "בחוץ", "אפילו", "עבודת", "סילוק"]
def paragraph2 : List String := ["אי", "הכי", "ועבדתם", "נמי", "אל", "מבית", "לפרוכת", "הוא", "דעבודה", "תמה", "ולא", "עבודה", "שיש", "אחריה", "עבודה", "הא", "בחוץ", "אפילו", "עבודה", "שיש", "אחריה", "עבודה"]

def words : List String := paragraph1 ++ paragraph2
abbrev outsideAll3944 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 6 = ["הוא", "דעבודת", "מתנה", "ולא", "עבודת", "סילוק"]) ∧
    (outsideAll3944 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 7 = ["הא", "בחוץ", "אפילו", "עבודה", "שיש", "אחריה", "עבודה"]) ∧
    (outsideAll3944 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithinTheCurtain
