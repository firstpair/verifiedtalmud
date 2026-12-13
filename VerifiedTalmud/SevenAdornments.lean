import VerifiedTalmud.Catalog
/-! 11:3:5. TEXT Compare the enumeration, the two counts, and the identification of Rabbi. -/
namespace Talmud.SevenAdornments
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "מְנַסְיָא", "אוֹמֵר.", "הַנּוֹי", "וְהַכֹּחַ", "וְהָעוֹשֶׁר", "וְהַחָכְמָה", "וְהַשֵּׂיבָה", "וְהַכָּבוֹד", "וְהַבָּנִים", "לַצַּדִּיקִים", "נָאֶה", "לָהֶם", "וְנָאֶה", "לָעוֹלָם.", "מַה", "טַעַם.", "עֲטֶרֶת", "תִּפְאֶרֶת", "שֵׂיבָה", "בְּדֶרֶךְ", "צְדָקָה", "תִּימָּצֵא.", "עֲטֶרֶת", "זְקֵינִים", "בְּנֵי", "בָנִים", "וְתִפְאֶרֶת", "בָּנִים", "אֲבוֹתָם.", "תִּפְאֶרֶת", "בַּחוּרִים", "כּוֹחָם", "וַהֲדַר", "זְקֵינִים", "שֵׂיבָה.", "וְאוֹמֵר", "וְנֶגֶד", "זְקֵינָיו", "כָּבוֹד.", "תַּנֵּי.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "אֵילּוּ", "שֶׁבַע", "מִידּוֹת", "שֶׁמָּנוּ", "חֲכָמִים", "בַּצַּדִּיקִים", "כּוּלָּן", "נִתְקַיְימוּ", "בְּרִבִּי", "וּבָנָיו.", "רִבִּי", "יוּחָנָן", "אוֹמֵר.", "כָּל", "שֶׁבַע", "מִידּוֹת", "שֶׁאָמְרוּ", "חֲכָמִים", "בַּצַּדִּיקִים", "הָיוּ", "בְרִבִּי.", "מָאן", "רִבִּי.", "הוּא", "רִבִּי", "הוּא", "רִבִּי", "יְהוּדָה", "הַנָּשִׂיא.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "הוּא", "רִבִּי", "הוּא", "רִבִּי", "יוּדָן", "הַנָּשִׂיא", "הוּא", "רַבֵּינוּ."]

def virtues := (words.drop 5).take 7
def teaches (p : Person) := p = «rabbi-shimon-b-menasya» ∧ words[3]? = some "מְנַסְיָא"
def identifies (p q : Person) := p = «rabbi-abahu» ∧ q = «rabi» ∧ words[79]? = some "אַבָּהוּ." ∧
  words[87]? = some "רַבֵּינוּ."

theorem count : teaches «rabbi-shimon-b-menasya» ∧ virtues.length = 7 ∧ virtues.Nodup ∧
    words[49]? = some "שֶׁבַע" ∧ words[49]? = words[62]? := by unfold teaches; decide

theorem ruler : identifies «rabbi-abahu» «rabi» ∧ words[75]? = some "יְהוּדָה" ∧
    words[84]? = some "יוּדָן" ∧ words[72]? = words[81]? := by unfold identifies; decide

theorem scope : teaches «rabbi-shimon-b-menasya» ∧ words[57]? = some "וּבָנָיו." ∧
    words[68]? = some "בְרִבִּי." ∧ words[69]? = some "מָאן" := by unfold teaches; decide

end Talmud.SevenAdornments
