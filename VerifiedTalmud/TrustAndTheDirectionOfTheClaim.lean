import VerifiedTalmud.Catalog
/-! 6:8:2. Record the stated range of reliance for an exemption claim and the extension to leniency in the obligation case. A false value means the cited contrast gives no warrant. Intersect the two ranges. Restriction is the common case. -/
namespace Talmud.TrustAndTheDirectionOfTheClaim
open Catalog

def words : List String := ["הלכה:", "תַּמָּן", "תַּנֵּינָן", "נֶאֱמָנִין", "עַל", "הַלֶּקֶט", "וְעַל", "הַשִּׁכְחָה", "וְעַל", "הַפֵּיאָה", "בְּשָׁעָתָן.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵן.", "תַּמָּן", "שֶׁתִּיקֻּנוֹ", "פָטוּר", "בְּרַם", "הָכָא", "שֶׁתִּיקּוּנוֹ", "חַיָיב.", "וְתַנִּי", "כֵן", "אֶת", "שֶׁתִּיקּוּנוֹ", "פָטוּר", "נֶאֱמָן", "לְהַחֲמִיר", "בְּרַם", "הָכָא", "פֵּירוּשׁוֹ", "לְהָקֵל", "נֶאֱמָן."]

abbrev supported1783 (obligating lenient : Bool) := obligating || !lenient

theorem textualCase (l : Bool) :
    ((words.drop 15).take 7 = ["תַּמָּן", "שֶׁתִּיקֻּנוֹ", "פָטוּר", "בְּרַם", "הָכָא", "שֶׁתִּיקּוּנוֹ", "חַיָיב."] ∧
     (words.drop 29).take 5 = ["בְּרַם", "הָכָא", "פֵּירוּשׁוֹ", "לְהָקֵל", "נֶאֱמָן."]) ∧
    (supported1783 true l ≠ supported1783 false l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (o l : Bool) :
    ((words.drop 24).take 5 = ["אֶת", "שֶׁתִּיקּוּנוֹ", "פָטוּר", "נֶאֱמָן", "לְהַחֲמִיר"] ∧
     (words.drop 29).take 5 = ["בְּרַם", "הָכָא", "פֵּירוּשׁוֹ", "לְהָקֵל", "נֶאֱמָן."]) ∧
    ((supported1783 o l = true ∧ supported1783 (!o) l = true) ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

end Talmud.TrustAndTheDirectionOfTheClaim
