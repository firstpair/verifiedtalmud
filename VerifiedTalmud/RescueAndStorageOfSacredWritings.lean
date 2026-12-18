import VerifiedTalmud.Catalog
/-! 16:1:1. Test candidate restrictions on the covered sacred writings. Hold the language fixed at the original for this comparison. Assume a common eligibility test for the two duties. Demand rescue even for an unread original and storage even for a translation in use. Test whether these two examples suffice for universal coverage within this model. -/
namespace Talmud.RescueAndStorageOfSacredWritings
open Catalog

def words : List String := ["משנה:", "כָּל", "כִּתְבֵי", "הַקּוֹדֶשׁ", "מַצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה", "בֵּין", "שֶׁקּוֹרִין", "בָּהֶן", "וּבֵין", "שֶׁאֵינָן", "קוֹרִין", "בָּהֶן", "אַף", "עַל", "פִּי", "שֶׁכְּתוּבִים", "בְּכָל", "לָשׁוֹן", "טְעוּנִים", "גְּנִיזָה.", "מִפְּנֵי", "מָה", "אֵין", "קוֹרִין", "בָּהֶן", "מִפְּנֵי", "בִיטּוּל", "בֵּית", "הַמִּדְרָשׁ."]

abbrev qualifies1816 (read translated : Bool) (readOnly originalOnly : Bool) := (!readOnly || read) && (!originalOnly || !translated)

theorem textualCase (a b : Bool) :
    ((words.drop 1).take 14 = ["כָּל", "כִּתְבֵי", "הַקּוֹדֶשׁ", "מַצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה", "בֵּין", "שֶׁקּוֹרִין", "בָּהֶן", "וּבֵין", "שֶׁאֵינָן", "קוֹרִין", "בָּהֶן"]) ∧
    ((∀ r, qualifies1816 r false a b = true) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 8).take 7 = ["בֵּין", "שֶׁקּוֹרִין", "בָּהֶן", "וּבֵין", "שֶׁאֵינָן", "קוֹרִין", "בָּהֶן"] ∧
     (words.drop 15).take 8 = ["אַף", "עַל", "פִּי", "שֶׁכְּתוּבִים", "בְּכָל", "לָשׁוֹן", "טְעוּנִים", "גְּנִיזָה."]) ∧
    ((qualifies1816 false false a b = true ∧ qualifies1816 true true a b = true) ↔ ∀ r t, qualifies1816 r t a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RescueAndStorageOfSacredWritings
