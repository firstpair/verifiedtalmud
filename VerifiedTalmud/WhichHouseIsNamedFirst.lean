import VerifiedTalmud.Catalog
/-! 2:8:4. If either deference or seniority explains priority in the quotation, the objection put to Rabbi Ila makes the order alone inconclusive about the explanation given by Rabbi Yehuda bar Pazi. If the elders are listed first on grounds of seniority, that order alone cannot establish deference. Rabbi Yehuda bar Pazi’s report of retraction supplies separate evidence. -/
namespace Talmud.WhichHouseIsNamedFirst
open Catalog

def words : List String := ["מַה", "זָכוּ", "בֵית", "הִלֵּל", "שֶׁתִּיקָּבַע", "הֲלָכָה", "כְדִבְרֵיהֶן.", "אָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי.", "שֶׁהָיוּ", "מַקְדִּימִין", "דִּבְרֵי", "בֵית", "שַׁמַּי", "לְדִבְרֵיהֶן.", "וְלֹא", "עוֹד", "אֶלָּא", "שֶׁהָיוּ", "רוֹאֵין", "דִּבְרֵי", "בֵית", "שַׁמַּי", "וְחוֹזְרִין", "בָהֶן.", "הָתִיב", "רִבִּי", "סִימוֹן", "בַּר", "זֶבֶד", "קוֹמֵי", "רִבִּי", "אִילָא.", "אוֹ", "נֹאמַר.", "תְּנָיָיה", "חַמְתּוֹן", "סַבִּין", "מִינּוֹן", "וְאַקְדְּמוֹן.", "וְהָא", "תַנֵּי.", "מַעֲשֶׂה", "שֶׁהָלְכוּ", "זִקְנֵי", "בֵית", "שַׁמַּי", "וְזִקְנֵי", "בֵית", "הִלֵּל", "לְבַקֵּר", "אֶת", "יוֹחָנָן", "בֶּן", "הַחוֹרוֹנִי.", "נֹאמַר.", "זְקֵינֵינוּ", "וְזִקְנֵיכֶם.", "אָמַר", "רִבִּי", "זְעוּרָה", "רַב", "חוּנָה", "בְשֶׁם", "רַב.", "הֲלָכָה", "כְבֵית", "שַׁמַּי.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בְשֶׁם", "רַב.", "מִמַּה", "שֶׁסִּילְּקוּ", "בֵית", "שַׁמַּי", "לְבֵית", "הִלֵּל.", "הָדָא", "אָמְרָה.", "הֲלָכָה", "כְדִבְרֵיהֶן."]

def leads (deference age : Bool) := deference || age

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 8).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 34).take 2 = ["רִבִּי", "אִילָא."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 12).take 6 = ["שֶׁהָיוּ", "מַקְדִּימִין", "דִּבְרֵי", "בֵית", "שַׁמַּי", "לְדִבְרֵיהֶן."] ∧
     (words.drop 36).take 7 = ["אוֹ", "נֹאמַר.", "תְּנָיָיה", "חַמְתּוֹן", "סַבִּין", "מִינּוֹן", "וְאַקְדְּמוֹן."]) ∧
    ((leads true a = leads false a) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d a : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 18).take 10 = ["וְלֹא", "עוֹד", "אֶלָּא", "שֶׁהָיוּ", "רוֹאֵין", "דִּבְרֵי", "בֵית", "שַׁמַּי", "וְחוֹזְרִין", "בָהֶן."] ∧
     (words.drop 58).take 3 = ["נֹאמַר.", "זְקֵינֵינוּ", "וְזִקְנֵיכֶם."]) ∧
    ((leads d a = true ∧ d = false) ↔ d = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.WhichHouseIsNamedFirst
