import VerifiedTalmud.Catalog
/-! 9:3:2. The flags record legs extended and hands on the heart. Each flag gives the direction one body’s head points. Rabbi Yitzḥak son of Rabbi Elazar compares this to roasted fish laid head to tail. -/
namespace Talmud.BurialPostureSigns
open Catalog

def words : List String := ["הלכה:", "אֵי", "זֶהוּ", "מֻשְׁכַּב", "כְּדַרְכּוֹ.", "רַגְלָיו", "מְפוּשָׁטוֹת", "וְיָדָיו", "עַל", "לִבּוֹ.", "אֲבָל", "אִם", "מְצָאוֹ", "קַמְצוּץ.", "אֲנִי", "אוֹמֵר.", "גַּל", "נָפַל", "עָלָיו", "וַהֲרָגוֹ.", "וְהָתַנֵּי.", "מָצָא", "שְׁנַיִם", "רָאשֵׁיהֶם", "בְּצַד", "מַרְגְּלוֹתֵיהֶם", "נוֹטְלָן", "וְאֶת", "תְּפוּסָתָן.", "סָבְרִין", "מֵימַר.", "קַמְצוּץ", "מָהוּ.", "רָאשֵׁיהֶם", "בְּצַד", "מַרְגְּלוֹתֵיהֶם.", "אָמַר", "רִבִּי", "יִצְחָק", "בֵּירִבִּי", "אֶלְעָזָר.", "כְּגוֹן", "אֵילֵּין", "נוּנַיָּא", "צְלִיָיא", "רֵישֵׁי", "דְּהֵן", "גַּבֵּי", "עוּקְצֵיהּ", "דְּהֵן", "עוּקְצֵיהּ", "דְּהֵן", "גַּבֵּי", "רֵישֵׁיהּ", "דְּהֵן."]

abbrev usual (legsOut handsOnHeart : Bool) := legsOut && handsOnHeart
abbrev headToFoot (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 38).take 3 = ["יִצְחָק", "בֵּירִבִּי", "אֶלְעָזָר."]) else
  false

theorem textualCase (l h : Bool) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 5).take 5 = ["רַגְלָיו", "מְפוּשָׁטוֹת", "וְיָדָיו", "עַל", "לִבּוֹ."]) ∧
    (usual l h = true ↔ l = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 23).take 3 = ["רָאשֵׁיהֶם", "בְּצַד", "מַרְגְּלוֹתֵיהֶם"]) ∧
    (headToFoot a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BurialPostureSigns
