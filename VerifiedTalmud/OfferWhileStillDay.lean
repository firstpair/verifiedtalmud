import VerifiedTalmud.Catalog
/-! 1:1:9. A true flag means it was offered while it was still day. The passage applies the same remedy to both prohibitions. Rabbi Abbahu’s own case concerns the fourteenth falling on the Sabbath. -/
namespace Talmud.OfferWhileStillDay
open Catalog

def words : List String := ["כְּהָדָא", "לֹא", "יָלִין", "חֵלֶב", "חַגִּי", "עַד", "בּוֹקֶר.", "וְאֵימוֹרֵי", "חוֹל", "קְרֵיבִין", "בְּיוֹם", "טוֹב.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "קִיַימְתִּיהָ", "בְּשֶׁחָל", "אַרְבָּעָה", "עָשָׂר", "לִהְיוֹת", "בַּשַּׁבָּת.", "אֵין", "חֲגִיגָה", "בָאָה", "עִמּוֹ.", "אָמְרָה", "תוֹרָה.", "הַקְרִיבֵהוּ", "מִבְּעוֹד", "יוֹם", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "בַּל", "תָּלִין.", "וְהָכָא.", "הַקְרִיבֵהוּ", "מִבְּעוֹד", "יוֹם", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "בַּל", "תְּאַחֵר.", "אָמַר", "רִבִּי", "חִינְנָא.", "אִילּוּ", "עָבַר", "וְהֵבִיא", "שֶׁמָּא", "אֵינוֹ", "כָשֵׁר.", "מֵאַחַר", "שֶׁאִילּוּ", "עָבַר", "וְהֵבִיא", "כָּשֵׁר", "עוֹבֵר."]

abbrev atRisk (byDay : Bool) := !byDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 14).take 1 = ["אַבָּהוּ."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 27).take 8 = ["הַקְרִיבֵהוּ", "מִבְּעוֹד", "יוֹם", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "בַּל", "תָּלִין."]) ∧
    (atRisk d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 36).take 8 = ["הַקְרִיבֵהוּ", "מִבְּעוֹד", "יוֹם", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "בַּל", "תְּאַחֵר."]) ∧
    (atRisk a = atRisk b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OfferWhileStillDay
