import VerifiedTalmud.Catalog
/-! 5:4:6. Model the object described by the Mishnah separately from the explanatory purpose of preventing nursing. The comparison does not decide any unmentioned case. Keep the animal and covering fixed. Compare two proposed intentions without assuming either succeeds. -/
namespace Talmud.ThePurposeOfTheCowsCovering
open Catalog

def words : List String := ["וְלֹא", "פָּרָה", "בְּעוֹר", "הַקּוּפָּד.", "שֶׁהוּא", "נוֹתֵן", "עוֹר", "קוּפָּד", "בֵּין", "דַּדֶּיהָ", "בִּשְׁבִיל", "שֶׁלֹּא", "תֵינִק", "אֶת", "בְּנָהּ."]

abbrev covered1813 (cow hide : Bool) := cow && hide
abbrev intended1813 (cow hide prevent : Bool) := covered1813 cow hide && prevent

theorem textualCase (c h p : Bool) :
    ((words.drop 0).take 4 = ["וְלֹא", "פָּרָה", "בְּעוֹר", "הַקּוּפָּד."] ∧
     (words.drop 10).take 5 = ["בִּשְׁבִיל", "שֶׁלֹּא", "תֵינִק", "אֶת", "בְּנָהּ."]) ∧
    ((covered1813 c h = true ∧ intended1813 c h p = false) ↔ c = true ∧ h = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> cases p <;> decide

theorem consequence (c h a b : Bool) :
    ((words.drop 4).take 11 = ["שֶׁהוּא", "נוֹתֵן", "עוֹר", "קוּפָּד", "בֵּין", "דַּדֶּיהָ", "בִּשְׁבִיל", "שֶׁלֹּא", "תֵינִק", "אֶת", "בְּנָהּ."]) ∧
    (intended1813 c h a ≠ intended1813 c h b ↔ covered1813 c h = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> cases a <;> cases b <;> decide

end Talmud.ThePurposeOfTheCowsCovering
