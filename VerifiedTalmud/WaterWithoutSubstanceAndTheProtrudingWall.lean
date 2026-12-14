import VerifiedTalmud.Catalog
/-! 8:6:3–4. The first flag marks Rebbi Judah’s view, the second a substance with consistency. Water has none, so he exempts it. “Rebbi Yudan” here reports the Tanna Rebbi Judah (the English renders it so), so rabbi-yudan is not linked. The flags mark a partition and its extending into the hollow of the cistern; both are needed. Rebbi Huna (רבי הונא) is linked to rebbi-huna, the Amora of the Land of Israel. -/
namespace Talmud.WaterWithoutSubstanceAndTheProtrudingWall
open Catalog

def paragraph3 : List String := ["מִיחְלַף", "שִׁיטַּת", "רִבִּי", "יְהוּדָה.", "תַּמָּן", "אָמַר.", "רִבִּי", "יוּדָן", "פּוֹטֵר", "בַּמַּיִם.", "שֶׁאֵין", "בָּהֶן", "מַמָּשׁ.", "וָכָא", "אָמַר", "הָכֵין."]
def paragraph4 : List String := ["אָמַר", "רִבִּי", "הוּנָא.", "וְהוּא", "שֶׁתְּהֵא", "מְחִיצָה", "בוֹלֶטֶת", "לְתוֹךְ", "חָלָל", "שֶׁלְבּוֹר."]

def words : List String := paragraph3 ++ paragraph4
abbrev exempts (judah substance : Bool) : Bool := judah && !substance
abbrev validPartition (partition protrudes : Bool) : Bool := partition && protrudes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["שִׁיטַּת", "רִבִּי", "יְהוּדָה."]) else
  if p = «rebbi-huna» then decide ((words.drop 16).take 3 = ["אָמַר", "רִבִּי", "הוּנָא."]) else
  false

theorem textualCase (j s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 6).take 7 = ["רִבִּי", "יוּדָן", "פּוֹטֵר", "בַּמַּיִם.", "שֶׁאֵין", "בָּהֶן", "מַמָּשׁ."]) ∧
    (exempts j s = true ↔ (j = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases s <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 19).take 7 = ["וְהוּא", "שֶׁתְּהֵא", "מְחִיצָה", "בוֹלֶטֶת", "לְתוֹךְ", "חָלָל", "שֶׁלְבּוֹר."]) ∧
    (validPartition p e = true ↔ (p = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.WaterWithoutSubstanceAndTheProtrudingWall
