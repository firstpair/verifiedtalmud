import VerifiedTalmud.Catalog
/-! 2:1:3. Model the two readings of the verse by comparing the proposed broad completion test with the restricted one. In the explanation, consummation completes and the declaration by itself does not. The ordered pair records completion and exclusion of the other brothers. The declaration alone is exactly the intermediate state. -/
namespace Talmud.FinalityAndTheEffectOfMaamar
open Catalog

def words : List String := ["יְבָמָהּ", "יָבֹא", "עָלֶיהָ.", "זֶה", "הַבִּיאָה.", "וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה.", "זֶה", "הַמַּאֲמָר.", "יָכוֹל", "יְהֵא", "כְשֵׁם", "שֶׁהַבִּיאָה", "גוֹמֶרֶת", "בָּהּ", "כָּךְ", "יְהֵא", "מַאֲמָר", "גּוֹמֵר", "בָּהּ.", "תַּלמוּד", "לוֹמַר", "וְיִבְּמָהּ.", "עוּרָה", "אֶת", "כָּל", "הַפָּרָשָׁה", "כּוּלָּהּ", "לְיִיבּוּם.", "הַבִּיאָה", "גוֹמֶרֶת", "בָּהּ", "וְאֵין", "הַמַּאֲמָר", "גּוֹמֵר", "בָּהּ.", "אִם", "כֵּן", "מַה", "הוֹעִיל", "בָּהּ", "מַאֲמָר.", "לְאוֹסְרָהּ", "לָאַחִין."]

def effect (union declaration : Bool) := (union, union || declaration)

theorem textualCase (union declaration : Bool) :
    ((words.drop 0).take 5 = ["יְבָמָהּ", "יָבֹא", "עָלֶיהָ.", "זֶה", "הַבִּיאָה."] ∧
     (words.drop 5).take 5 = ["וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה.", "זֶה", "הַמַּאֲמָר."] ∧
     (words.drop 10).take 11 = ["יָכוֹל", "יְהֵא", "כְשֵׁם", "שֶׁהַבִּיאָה", "גוֹמֶרֶת", "בָּהּ", "כָּךְ", "יְהֵא", "מַאֲמָר", "גּוֹמֵר", "בָּהּ."] ∧
     (words.drop 21).take 3 = ["תַּלמוּד", "לוֹמַר", "וְיִבְּמָהּ."]) ∧
    ((effect union declaration).1 ≠ (union || declaration) ↔ union = false ∧ declaration = true) := by
  refine ⟨by decide, ?_⟩
  cases union <;> cases declaration <;> decide

theorem consequence (union declaration : Bool) :
    ((words.drop 30).take 7 = ["הַבִּיאָה", "גוֹמֶרֶת", "בָּהּ", "וְאֵין", "הַמַּאֲמָר", "גּוֹמֵר", "בָּהּ."] ∧
     (words.drop 37).take 8 = ["אִם", "כֵּן", "מַה", "הוֹעִיל", "בָּהּ", "מַאֲמָר.", "לְאוֹסְרָהּ", "לָאַחִין."]) ∧
    (effect union declaration = (false,true) ↔ union = false ∧ declaration = true) := by
  refine ⟨by decide, ?_⟩
  cases union <;> cases declaration <;> decide

end Talmud.FinalityAndTheEffectOfMaamar
