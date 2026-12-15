import VerifiedTalmud.Catalog
/-! 17a:14–15. Restrict to offspring resembling another species. Model the two hypothetical limitations if each verse were read alone. A voluntary offering with no ancestral precedent distinguishes the readings in the reverse direction. These are tentative readings. -/
namespace Talmud.TwoLimitsOnTheResemblanceExclusion
open Catalog

def paragraph14 : List String := ["והא", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "כב,", "כז)", "שור", "או", "כשב", "פרט", "לכלאים", "או", "עז", "פרט", "לנדמה"]
def paragraph15 : List String := ["צריכא", "דאי", "מהתם", "הוה", "אמינא", "ה\"מ", "היכא", "דלא", "נחת", "לדרי", "אבל", "היכא", "דנחת", "אימא", "לא", "ואי", "מהכא", "הוה", "אמינא", "ה\"מ", "לגבי", "קרבן", "חובה", "אבל", "נדבה", "לא", "צריכא"]

def words : List String := paragraph14 ++ paragraph15
abbrev levOnly (ancestral : Bool) := !ancestral
abbrev numOnly (obligatory : Bool) := obligatory

theorem textualCase (a o : Bool) :
    ((words.drop 13).take 4 = ["או", "עז", "פרט", "לנדמה"] ∧
     (words.drop 27).take 5 = ["אבל", "היכא", "דנחת", "אימא", "לא"]) ∧
    ((levOnly a = false ∧ numOnly o = true) ↔ a = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem consequence (a o : Bool) :
    ((words.drop 37).take 6 = ["לגבי", "קרבן", "חובה", "אבל", "נדבה", "לא"]) ∧
    ((levOnly a = true ∧ numOnly o = false) ↔ a = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.TwoLimitsOnTheResemblanceExclusion
