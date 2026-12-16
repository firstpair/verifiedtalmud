import VerifiedTalmud.Catalog
/-! 1:2:12. Rav Kahana explains his long prayer to Ḥiyya bar Abba by citing his descent from Eli. The account excludes sacrifice as the means. The argument allows atonement through prayer. This is a claim of possibility. -/
namespace Talmud.PrayerForTheHouseOfEli
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "וָוה", "הֲוָה", "קָאִים", "מַצְלֵי.", "עָאַל", "רַב", "כַּהֲנָא", "וְקָם", "לֵיהּ", "מִן", "חוֹרֵי", "מַצְלֵי.", "חֲסַל", "רִבִּי", "חִיָיה", "וִיתִיב", "לֵיהּ", "בְּגִין", "דְּלָא", "מֵיעֲבַר", "קוֹמוֹי.", "שָׁרֵי", "רַב", "כַּהֲנָא", "מַאֲרִיךְ", "בִּצְלוּתֵיהּ.", "כֵּיוָן", "דַּחֲסַל", "אֲמַר.", "כֵּן", "אַתּוּן", "נְהִגִין", "לִצְעוּרֵי", "רַבְּכוֹן.", "אֲמַר", "לֵיהּ.", "רִבִּי.", "אֲנָא", "מִבֵּית", "עֵלִי", "קָאֲתִינָא.", "דִּכְתִיב", "בָּהוּ", "אִם", "יִתְכַּפֵּר", "עֲוֹן", "בֵּית", "עֵלִי", "בְּזֶבַח", "וּמִנְחָה.", "בְּזֶבַח", "וּמִנְחָה", "אֵין", "מִתְכַּפֵּר.", "אֲבָל", "מִתְכַּפֵּר", "בִּתְפִילָּה.", "וּצְלִי", "עֲלוֹי", "וְזָכָה", "לְמֵיסַב", "עַד", "דְּאִיתְעַבְּדוֹן", "טוּפְרוֹי", "סוּמְקִין", "כְּהָדָא", "רַקִּקָה."]

abbrev avenue105 (_sacrifice prayer : Bool) := prayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "וָוה"]) else
  if p = «eli» then decide ((words.drop 49).take 2 = ["בֵּית", "עֵלִי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «eli» = true ∧
     (words.drop 46).take 7 = ["אִם", "יִתְכַּפֵּר", "עֲוֹן", "בֵּית", "עֵלִי", "בְּזֶבַח", "וּמִנְחָה."] ∧
     (words.drop 53).take 4 = ["בְּזֶבַח", "וּמִנְחָה", "אֵין", "מִתְכַּפֵּר."]) ∧
    (avenue105 s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «eli» = true ∧
     (words.drop 57).take 3 = ["אֲבָל", "מִתְכַּפֵּר", "בִּתְפִילָּה."]) ∧
    (avenue105 s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PrayerForTheHouseOfEli
