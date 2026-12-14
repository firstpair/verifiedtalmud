import VerifiedTalmud.Catalog
/-! 3:5:11. The flags record an Israelite and compulsion to transgress. The verse places the sanctification among the children of Israel. The same flags. The proof is reported by Rabbi Nisi in the name of Rabbi Lazar; neither is linked. -/
namespace Talmud.GentilesAndSanctifyingTheName
open Catalog

def words : List String := ["רִבִּי", "אַבִינָּא", "בְּעָא", "רִבִּי", "אִמִּי.", "גּוֹיִם", "מָהוּ", "שֶׁיְּהוּ", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵׁם.", "אָמַר", "לֵיהּ", "וְנִקְדַּשְׁתִּי", "בְּתוֹךְ", "בְּנֵי", "יִשְׂרָאֵל.", "יִשְׂרָאֵל", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵׁם", "וְאֵין", "הַגּוֹיִם", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵׁם.", "רִבִּי", "נִיסַי", "בְשֵׁם", "רִבִּי", "לָעְזָר", "שָׁמַע", "לָהּ", "מֵהָדָא.", "לַדָּבָר", "הַזֶּה", "יִסְלַח", "יי", "לְעַבְדֶּךָ", "וגו׳.", "יִשְׂרָאֵל", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵׁם", "וְאֵין", "הַגּוֹיִם", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵׁם."]

abbrev mustSanctify (israelite compelledToTransgress : Bool) := israelite && compelledToTransgress

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avina» then decide ((words.drop 0).take 2 = ["רִבִּי", "אַבִינָּא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 3).take 2 = ["רִבִּי", "אִמִּי."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 5).take 6 = ["גּוֹיִם", "מָהוּ", "שֶׁיְּהוּ", "מְצוּוִּין", "עַל", "קִידּוּשׁ"]) ∧
    (mustSanctify false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 37).take 5 = ["לַדָּבָר", "הַזֶּה", "יִסְלַח", "יי", "לְעַבְדֶּךָ"]) ∧
    (mustSanctify i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GentilesAndSanctifyingTheName
