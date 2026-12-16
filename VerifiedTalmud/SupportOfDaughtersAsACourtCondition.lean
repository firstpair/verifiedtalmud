import VerifiedTalmud.Catalog
/-! 4:12:1. Take a daughter covered by this clause. The two components are residence at home and support from the estate under this provision alone. Interpret a court stipulation as binding independently of express writing. Eligibility here is limited to the daughters described in the clause. -/
namespace Talmud.SupportOfDaughtersAsACourtCondition
open Catalog

def words : List String := ["משנה:", "בְּנָן", "נוּקְבָּן", "דְּיִהַוְיָן", "לֵיכִי", "מִינַאי", "אִינּוּן", "תְּהוֹן", "יָתְבָן", "בְּבֵיתִי", "וּמִתְזְנָן", "מִנִּכְסַי", "עַד", "דְּיִתְנַסְבָן", "לְגוּבְרִין", "חַיָיב", "שֶׁהוּא", "תְנַיי", "בֵּית", "דִּין."]

abbrev rights1071 (daughter married : Bool) := (daughter && !married, daughter && !married)
abbrev enforce1071 (_written daughter married : Bool) := rights1071 daughter married

theorem textualCase (m : Bool) :
    ((words.drop 1).take 14 = ["בְּנָן", "נוּקְבָּן", "דְּיִהַוְיָן", "לֵיכִי", "מִינַאי", "אִינּוּן", "תְּהוֹן", "יָתְבָן", "בְּבֵיתִי", "וּמִתְזְנָן", "מִנִּכְסַי", "עַד", "דְּיִתְנַסְבָן", "לְגוּבְרִין"]) ∧
    ((rights1071 true m).1 = (rights1071 true m).2 ∧ ((rights1071 true m).2 = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d m : Bool) :
    ((words.drop 15).take 5 = ["חַיָיב", "שֶׁהוּא", "תְנַיי", "בֵּית", "דִּין."]) ∧
    (enforce1071 false d m = enforce1071 true d m ∧ (enforce1071 false d m = (true,true) ↔ d = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.SupportOfDaughtersAsACourtCondition
