import VerifiedTalmud.Catalog
/-! 7:7:6. The flag selects only this paragraph’s post-entry case. The ordinary evidentiary rules for other cases are left open. Separate the assertion of a condition from evidence for it. Test only the class that can arise spontaneously after entry. -/
namespace Talmud.TheStipulationForASpontaneousCondition
open Catalog

def words : List String := ["מַתְנִיתָא", "בְּמוּמִין", "שֶׁאֵין", "דַּרְכָּן", "לְהִיוָולֵד.", "אֲבָל", "בְּמוּמִין", "שֶׁדַּרְכָּן", "לְהִיוָולֵד", "אֲפִילוּ", "מִשֶּׁנִּכְנְסָה", "לִרְשׁוּת", "הַבַּעַל", "הַבַּעַל", "צָרִיךְ", "לְהָבִיא", "רְאָיָיה", "וְלוֹמַר.", "הִתְנֵיתִי", "עִמָּהּ."]

abbrev special1074 (canArise entered : Bool) := canArise && entered
abbrev unmet1074 (a e stipulated proved : Bool) := special1074 a e && !(stipulated && proved)

theorem textualCase (a : Bool) :
    ((words.drop 0).take 20 = ["מַתְנִיתָא", "בְּמוּמִין", "שֶׁאֵין", "דַּרְכָּן", "לְהִיוָולֵד.", "אֲבָל", "בְּמוּמִין", "שֶׁדַּרְכָּן", "לְהִיוָולֵד", "אֲפִילוּ", "מִשֶּׁנִּכְנְסָה", "לִרְשׁוּת", "הַבַּעַל", "הַבַּעַל", "צָרִיךְ", "לְהָבִיא", "רְאָיָיה", "וְלוֹמַר.", "הִתְנֵיתִי", "עִמָּהּ."]) ∧
    (special1074 a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 13).take 7 = ["הַבַּעַל", "צָרִיךְ", "לְהָבִיא", "רְאָיָיה", "וְלוֹמַר.", "הִתְנֵיתִי", "עִמָּהּ."]) ∧
    (unmet1074 true true true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheStipulationForASpontaneousCondition
