import VerifiedTalmud.Catalog
/-! 14:2:3. Rabbi Abbahu’s report from Rabbi Yoḥanan brings the garlic example under the permission to mix only when no further grinding is needed. Adding the completion qualification reported by Rabbi Yehuda ben Pazi and others changes the mixing test exactly for otherwise eligible mixing that completes the work. -/
namespace Talmud.AbbahuGarlicPreparation
open Catalog

def words : List String := ["עוֹשִׂין", "יֵינוֹמֵילִין", "בַּשַּׁבָּת.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "יַיִן", "וּדְבַשׁ", "וְפִילְפְּלִין.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מוּתָּר", "לְעָרֵב", "וְאָסוּר", "לִשְׁחוֹק.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֶת", "שֶׁהוּא", "מִשּׁוּם", "תַּעֲרוֹבֶת", "מוּתָּר.", "מִשּׁוּם", "שְׁחִיקָה", "אָסוּר.", "וְהָכָא.", "לֹא", "מִשּׁוּם", "תַּעֲרוֹבֶת", "אֲנָן", "קַיָימִין.", "רִבִּי", "יְהוּדָה", "בֶּן", "טִיטֻס", "רִבִּי", "יְהוּדָה", "בֶּן", "פָּזִי", "שִׁמָעוֹן", "בַּרַ", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "שַׁנְיָיא", "הִיא", "הָכָא", "שֶׁהִיא", "גְמַר", "מְלָאכָה.", "רִבִּי", "אַבָּהוֹ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מוּתָּר", "לְשַׁבֵּר", "וְאָסוּר", "לְקַבֵּץ.", "רִבִּי", "אַבָּהוֹ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "שׁוּם", "שֶׁשְּׁחָקוֹ.", "אִם", "הָיָה", "מְחוּסַּר", "שְׁחִיקָה", "אָסוּר.", "וְאִם", "לְעָרֵב", "אֶת", "שׁוּמְנָן", "מוּתָּר.", "תַּמָּן", "תַּנִּינָן.", "הַשּׁוּם", "וְהַבּוֹסֶר", "וְהַמְּלִילוֹת", "שֶׁרִיסְּקָן", "מִבְּעוֹד", "יוֹם.", "שֶׁהָיָה", "רַבִּי", "יִשְׁמָעֵאל", "אוֹמֵר.", "יִגְמוֹר", "מִשֶּׁתֶּחְשַׁךְ.", "וְרַבִּי", "עֲקִיבָה", "אוֹמֵר.", "לֹא", "יִגְמוֹר.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "שִׁמָעוֹן", "בַּרַ", "אָבָּא", "בְשֵׁם", "רִבִּי", "חֲנִינָא.", "לֹא", "נֶחְלְקוּ", "אֶלָּא", "בְחוּלִין.", "הַכֹּהֲנִים", "נָהֲגוּ", "בִתְרוּמַה", "כְרַבִּי", "יִשְׁמָעֵאל."]

def base (mix grind : Bool) := mix && !grind
def restricted (mix grind finish : Bool) := base mix grind && !finish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 59).take 2 = ["רִבִּי", "אַבָּהוֹ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 43).take 4 = ["רִבִּי", "יְהוּדָה", "בֶּן", "פָּזִי"]) else
  false

theorem textualCase (m g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 16).take 4 = ["מוּתָּר", "לְעָרֵב", "וְאָסוּר", "לִשְׁחוֹק."] ∧
     (words.drop 75).take 10 = ["אִם", "הָיָה", "מְחוּסַּר", "שְׁחִיקָה", "אָסוּר.", "וְאִם", "לְעָרֵב", "אֶת", "שׁוּמְנָן", "מוּתָּר."]) ∧
    (base m g = true ↔ m = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

theorem consequence (m g f : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 33).take 6 = ["וְהָכָא.", "לֹא", "מִשּׁוּם", "תַּעֲרוֹבֶת", "אֲנָן", "קַיָימִין."] ∧
     (words.drop 53).take 6 = ["שַׁנְיָיא", "הִיא", "הָכָא", "שֶׁהִיא", "גְמַר", "מְלָאכָה."]) ∧
    (base m g ≠ restricted m g f ↔ m = true ∧ g = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> cases f <;> decide

end Talmud.AbbahuGarlicPreparation
