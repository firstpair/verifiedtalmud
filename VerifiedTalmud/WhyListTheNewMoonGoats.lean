import VerifiedTalmud.Catalog
/-! 76b:14. An item needs separate mention unless it is included in the communal peace offerings and has nothing distinctive. The Festival goats are included. If both kinds of goat are included and equally distinctive, both must be listed or both omitted. The answer at 77a:1 supplies the difference: whether the New Moon is called an appointed time. -/
namespace Talmud.WhyListTheNewMoonGoats
open Catalog

def words : List String := ["וניתני", "נמי", "שעירי", "הרגלים", "הא", "תנא", "ליה", "זבחי", "שלמי", "צבור", "אי", "הכי", "שעירי", "ראשי", "חדשים", "נמי", "לא", "ניתני", "דהא", "תנא", "זבחי", "שלמי", "צבור", "אמרי"]

abbrev needed2156 (included distinct : Bool) := !included || distinct

theorem textualCase (d : Bool) :
    ((words.drop 0).take 10 = ["וניתני", "נמי", "שעירי", "הרגלים", "הא", "תנא", "ליה", "זבחי", "שלמי", "צבור"]) ∧
    (needed2156 true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i1 d1 i2 d2 : Bool) :
    ((words.drop 10).take 13 = ["אי", "הכי", "שעירי", "ראשי", "חדשים", "נמי", "לא", "ניתני", "דהא", "תנא", "זבחי", "שלמי", "צבור"]) ∧
    ((i1 = i2 ∧ d1 = d2) → needed2156 i1 d1 = needed2156 i2 d2) := by
  refine ⟨by decide, ?_⟩
  cases i1 <;> cases d1 <;> cases i2 <;> cases d2 <;> decide

end Talmud.WhyListTheNewMoonGoats
