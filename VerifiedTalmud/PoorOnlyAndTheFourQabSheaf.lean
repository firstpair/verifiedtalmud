import VerifiedTalmud.Catalog
/-! 6:1:1. The poor are included throughout. The second input adds access for the rich on the Sabbatical model. Fix a forgotten four-qab sheaf among one-qab sheaves. The schools accepting the two exceptional cases are opposite. -/
namespace Talmud.PoorOnlyAndTheFourQabSheaf
open Catalog

def words : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִין", "הֶבְקֵר", "לָעֲנִיִים", "הֶבְקֵר.", "וּבֵית", "הִלֵּל", "אוֹמְרִין", "אֵינוֹ", "הֶבְקֵר", "עַד", "שֶׁיַּבְקִיר", "אַף", "לָעֲשִׁירִים", "כִּשְׁמִיטָּה.", "כָּל", "עוֹמְרֵי", "הַשָּׂדֶה", "שֶׁל", "קַב", "קַב", "וְאֶחָד", "שֶׁל", "אַרְבַּעַת", "קַבִּין", "וְשָׁכְחוּ", "בוֹ.", "בֵּית", "שַׁמַּאי", "אוֹמֵר", "אֵינוֹ", "שִׁכְחָה", "וּבֵית", "הִלֵּל", "אוֹמְרִין", "שִׁכְחָה."]

abbrev abandoned1146 (hillel rich : Bool) := !hillel || rich
abbrev forgotten1146 (hillel : Bool) := hillel

theorem textualCase (r : Bool) :
    ((words.drop 1).take 16 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִין", "הֶבְקֵר", "לָעֲנִיִים", "הֶבְקֵר.", "וּבֵית", "הִלֵּל", "אוֹמְרִין", "אֵינוֹ", "הֶבְקֵר", "עַד", "שֶׁיַּבְקִיר", "אַף", "לָעֲשִׁירִים", "כִּשְׁמִיטָּה."]) ∧
    (abandoned1146 false r = abandoned1146 true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    ((words.drop 17).take 21 = ["כָּל", "עוֹמְרֵי", "הַשָּׂדֶה", "שֶׁל", "קַב", "קַב", "וְאֶחָד", "שֶׁל", "אַרְבַּעַת", "קַבִּין", "וְשָׁכְחוּ", "בוֹ.", "בֵּית", "שַׁמַּאי", "אוֹמֵר", "אֵינוֹ", "שִׁכְחָה", "וּבֵית", "הִלֵּל", "אוֹמְרִין", "שִׁכְחָה."]) ∧
    (abandoned1146 h false = !forgotten1146 h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PoorOnlyAndTheFourQabSheaf
