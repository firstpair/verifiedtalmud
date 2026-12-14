import VerifiedTalmud.Catalog
/-! 2:1:7. The flags record the father’s knowledge of the betrothal and of the entry into marriage. In the reported case the father removed her from the bridal chamber. Either missing consent suffices. -/
namespace Talmud.BetrothedWithConsentOnly
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בַּר", "כַּהֲנָא", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "קִידְּשָׁהּ", "לַדַּעַת", "וְהִכְנִיסָהּ", "שֶׁלֹּא", "לַדַּעַת.", "זֶה", "הָיָה", "מַעֲשֶׂה", "וּבָא", "אָבִיהָ", "וְהוֹצִיאָהּ", "מִגִּנּוּנָהּ.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "סֵימָן", "הֲוָה", "לוֹ.", "דַּהֲוָה", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "פְלִיג", "עַל", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "לֵית", "הִיא", "פְלִיגָא.", "הֵיךְ", "מַה", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "תַּמָּן.", "לֹא", "הַכֹּל", "מִמֶּנָּה", "לְהַשִּׂיא", "אֶת", "עַצְמָהּ", "וּלְהַפְסִיד", "מַעֲשֵׂה", "יָדֶיהָ", "לְאָבִיהָ.", "כֵּן", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר", "הָכָא.", "לֹא", "הַכֹּל", "מִמֶּנָּה", "לְהַשִּׂיא", "אֶת", "עַצְמָהּ", "וּלְהַפְסִיד", "מַעֲשֵׂה", "יָדֶיהָ", "עַל", "אָבִיהָ.", "אָתָא", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "קִידְּשָׁהּ", "שֶׁלֹּא", "לַדַּעַת", "וּכְנָסָהּ", "שֶׁלֹּא", "לַדַּעַת.", "זֶה", "הָיָה", "מַעֲשֶׂה", "וּבָא", "אָבִיהָ", "וְעָקַר", "קִידּוּשֶׁיהָ."]

abbrev complete (betrothalKnown entryKnown : Bool) := betrothalKnown && entryKnown

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 1).take 3 = ["בָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 5).take 3 = ["יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 10).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 26).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 43).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 5 = ["קִידְּשָׁהּ", "לַדַּעַת", "וְהִכְנִיסָהּ", "שֶׁלֹּא", "לַדַּעַת."]) ∧
    (complete true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (b e : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 4 = ["וּבָא", "אָבִיהָ", "וְהוֹצִיאָהּ", "מִגִּנּוּנָהּ."]) ∧
    (complete b e = false ↔ b = false ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.BetrothedWithConsentOnly
