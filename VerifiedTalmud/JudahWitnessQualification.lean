import VerifiedTalmud.Catalog
/-! 1:3:5. Compare reliance on the husband alone with the response requiring witnesses. Restrict to the escort requirement under discussion. Under the qualified reading, adding witnesses makes a difference precisely when the husband is present. -/
namespace Talmud.JudahWitnessQualification
open Catalog

def words : List String := ["תַּנֵּי.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "בַּעֲלָהּ", "נֶאֱמָן", "עָלֶיהָ", "מִקַּל", "וָחוֹמֶר.", "וּמַה", "אִם", "הַנִדָּה", "שֶׁחַיָיבִין", "עָלֶיהָ", "כָרֵת", "הֲרֵי", "הוּא", "נֵאֱמָן", "עָלֶיהָ.", "זוֹ", "שֶׁאֵין", "חַיָיבִין", "עָלֶיהָ", "כָרֵת", "אֵינוֹ", "דִין", "שֶׁיְּהֵא", "נֵאֱמָן", "עָלֶיהָ.", "אָמְרוּ", "לוֹ.", "לֹא.", "אִם", "אָמַרְתָּ", "בְּנִידָּה", "שֶׁיֵּשׁ", "לָהּ", "הֵיתֵר", "לְאַחַר", "אִיסּוּרָהּ.", "תֹּאמַר", "בְּזוֹ", "שֶׁאֵין", "לָהּ", "הֵיתֵר", "לְאַחַר", "אִיסּוּרָהּ.", "וְאוֹמֵר", "מַיִם", "גְּנוּבִים", "יִמְתָּקוּ", "וגו׳.", "אָמַר", "לָהֶן", "רִבִּי", "יְהוּדָה.", "גְּזֵירַת", "הַכָּתוּב", "הִיא.", "וְהֵבִיא", "הָאִישׁ", "אֶת", "אִשְׁתּוֹ", "אֶל", "הַכֹּהֵן", "וגו׳.", "אָמְרוּ", "לוֹ.", "וּבִלְבַד", "בְּעֵדִים."]

abbrev initial (husband : Bool) := husband
abbrev reply (husband witnesses : Bool) := husband && witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יוּדָה"]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["רִבִּי", "יוּדָה", "אוֹמֵר.", "בַּעֲלָהּ", "נֶאֱמָן", "עָלֶיהָ", "מִקַּל", "וָחוֹמֶר."] ∧
     (words.drop 66).take 4 = ["אָמְרוּ", "לוֹ.", "וּבִלְבַד", "בְּעֵדִים."]) ∧
    (initial h ≠ reply h w ↔ h = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 59).take 7 = ["וְהֵבִיא", "הָאִישׁ", "אֶת", "אִשְׁתּוֹ", "אֶל", "הַכֹּהֵן", "וגו׳."] ∧
     (words.drop 68).take 2 = ["וּבִלְבַד", "בְּעֵדִים."]) ∧
    (reply h true ≠ reply h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.JudahWitnessQualification
