import VerifiedTalmud.Catalog
/-! 5:1:5. ViaPartner means entry on the other partner’s share. The first-person claim of entering one’s own share is expressly set aside. Outward means the declarant bars the other from benefiting from him. Limit the decision to the two claims contrasted here. -/
namespace Talmud.ThePartnersShareAndTheDirectionOfTheVow
open Catalog

def words : List String := ["בְּתוֹךְ", "שֶׁלִּי", "אֲנִי", "נִכְנָס", "וְלֹא", "בְתוֹךְ", "שֶׁלָּךְ.", "וְאַתְּ", "אָמַר.", "כּוֹפִין.", "לֹא", "עַל", "הָדָא", "אִיתְאֲמָרַת", "אֶלָּא", "עַל", "הָדָא.", "בְּתוֹךְ", "שֶׁלַּחֲבֵירָךְ", "אֲנִי", "נִכְנָס", "וְלֹא", "לְתוֹךְ", "שֶׁלָּךְ.", "עֲלֵיהּ", "כּוֹפִין", "אֶת", "המוכר", "שֶׁיִּמְכּוֹר", "חֶלְקוֹ.", "בְּאוֹמֵר", "הֲנָיָיתִי", "עָלֶיךָ.", "אֲבָל", "בְּאוֹמֵר.", "הֲנָיָיתָךְ", "עָלַי.", "לֹא", "בְדָא."]

abbrev forced1133 (viaPartner outward : Bool) := viaPartner && outward

theorem textualCase (o : Bool) :
    ((words.drop 0).take 7 = ["בְּתוֹךְ", "שֶׁלִּי", "אֲנִי", "נִכְנָס", "וְלֹא", "בְתוֹךְ", "שֶׁלָּךְ."] ∧
     (words.drop 10).take 20 = ["לֹא", "עַל", "הָדָא", "אִיתְאֲמָרַת", "אֶלָּא", "עַל", "הָדָא.", "בְּתוֹךְ", "שֶׁלַּחֲבֵירָךְ", "אֲנִי", "נִכְנָס", "וְלֹא", "לְתוֹךְ", "שֶׁלָּךְ.", "עֲלֵיהּ", "כּוֹפִין", "אֶת", "המוכר", "שֶׁיִּמְכּוֹר", "חֶלְקוֹ."]) ∧
    (forced1133 true o ≠ forced1133 false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    ((words.drop 30).take 9 = ["בְּאוֹמֵר", "הֲנָיָיתִי", "עָלֶיךָ.", "אֲבָל", "בְּאוֹמֵר.", "הֲנָיָיתָךְ", "עָלַי.", "לֹא", "בְדָא."]) ∧
    (forced1133 p true ≠ forced1133 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePartnersShareAndTheDirectionOfTheVow
