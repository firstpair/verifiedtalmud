import VerifiedTalmud.Catalog
/-! 7:2:9. The flag marks the view that their blood defiles in the measure of a quarter-log. The paragraph ties each answer to that view. A true flag marks the first tanna, who declares it impure. Rabban Shimon ben Gamliel, who declares it pure, is not modeled because the catalog has two bearers of the name. -/
namespace Talmud.StillbornDecayQuestion
open Catalog

def words : List String := ["נְפָלִים", "מָהוּ", "שֶׁיְּהֵא", "לָהֶן", "רָקָב.", "מָאן", "דָּמַר.", "דָּמָן", "מְטַמֵּא", "בִּרְבִיעִית.", "יֵשׁ", "לָהֶן", "רָקָב.", "וּמָאן", "דָּמַר.", "אֵין", "דָּמָן", "מְטַמֵּא", "בִּרְבִיעִית.", "אֵין", "לָהֶן", "רָקָב.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "עֲפַר", "תְּלוּלִיּוֹת", "לָמָּה", "הוּא", "טָמֵא.", "מִפְּנֵי", "שֶׁהַנָּשִׁים", "קוֹבְרוֹת", "שָׁם", "נִפְלֵיהֶן.", "אָמַר", "רִבִּי", "יוּדָן", "אָבוֹי", "דְרִבִּי", "מַתַּנְיָיה.", "לֹא", "מִסְתַּבְּרָא", "דְלֹא", "דְּמוּכֵּי", "שְׁחִין", "קוֹבְרִין", "שָׁם", "אֵיבָרֵיהֶן.", "אִית", "לָךְ", "מֵימַר", "מִשֵּׁם", "רָקָב", "לֹא", "מִשֵּׁם", "מַגַּע", "כִּשְׂעוֹרָה.", "וְהָא", "תַנֵּי.", "נָטַל", "מִמֶּנּוּ", "עָפָר", "וּסְמָכוֹ", "לוֹ", "טָהוֹר.", "תִּיפְתָּר", "כְּהָדֵין", "תַּנָּיָיא", "דְתַנֵּי.", "עֲקָרוֹ", "מִמְּקוֹמוֹ", "טָמֵא.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "מְטָהֵר."]

abbrev decayApplies (bloodDefiles : Bool) := bloodDefiles
abbrev impure (firstTanna : Bool) := firstTanna

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yudan-the-father-of-rebbi-mattaniah1» then decide ((words.drop 37).take 4 = ["יוּדָן", "אָבוֹי", "דְרִבִּי", "מַתַּנְיָיה."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true ∧
     (words.drop 7).take 6 = ["דָּמָן", "מְטַמֵּא", "בִּרְבִיעִית.", "יֵשׁ", "לָהֶן", "רָקָב."] ∧
     (words.drop 15).take 7 = ["אֵין", "דָּמָן", "מְטַמֵּא", "בִּרְבִיעִית.", "אֵין", "לָהֶן", "רָקָב."]) ∧
    (decayApplies b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true ∧
     (words.drop 70).take 3 = ["עֲקָרוֹ", "מִמְּקוֹמוֹ", "טָמֵא."]) ∧
    (impure a ≠ impure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StillbornDecayQuestion
