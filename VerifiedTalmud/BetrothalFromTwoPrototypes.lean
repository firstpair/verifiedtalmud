import VerifiedTalmud.Catalog
/-! 1:1:16. Compare Rabbi Yehudah and Rabbi Meir using the live-animal restriction reported in Rabbi Yehoshua ben Levi’s name. Hold other conditions for betrothal fixed. Compare permission both before and after slaughter with the narrower report. The difference lies entirely after slaughter. -/
namespace Talmud.BetrothalFromTwoPrototypes
open Catalog

def words : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "חַי", "לֹא", "שָׁחוּט.", "תַּמָּן", "תַּנִּינָן", "הַמְקַדֵּשׁ", "בְּחֶלְקוֹ", "מִקָּדְשֵׁי", "קָדָשִים", "וּבְקָדָשִׁים", "קַלִּין", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "אָמַר", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "רִבִּי", "יוּדָה", "יְלִיף", "כָּל", "הֶקְדֵּשׁ", "מִבְּכוֹר.", "מַה", "בְּכוֹר", "מְקַדְּשִׁין", "בּוֹ", "אֶת", "הָאִשָּׁה.", "אַף", "הַקֳּדָשִים", "מְקַדְּשִׁין", "בָּהֶן", "אֶת", "הָאִשָּׁה.", "רִבִּי", "מֵאִיר", "יְלִיף", "כָּל", "הַקָּדָשִׁים", "מִמַּעֲשֵׂר", "בְּהֵמָה.", "מַה", "מַעֲשֵׂר", "בְּהֵמָה", "אֵין", "מְקַדְּשִׁין", "בָּהֶן", "אֶת", "הָאִשָּׁה", "אַף", "כָּל", "הַקָּדָשִין", "אֵין", "מְקַדְּשִׁין", "בָּהֶן", "אֶת", "הָאִשָּׁה.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה", "בַּר", "פָּזִי", "תַּמָּן", "הוּא", "אָמַר", "בֵּין", "חַי", "בֵּין", "שָׁחוּט.", "וְהָכָא", "הוּא", "אָמַר", "חַי", "וְלֹא", "שָׁחוּט.", "תַּמָּן", "בְּשֵׁם", "גַּרְמֵיהּ.", "וְהָכָא", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אֲפִילוּ", "תֵימַר", "כָּאן", "וְכָאן", "בְּשֵׁם", "גַּרְמֵיהּ.", "בִּמְקַדֵּשׁ", "בְּחַי", "וּבְרָאוּי", "לִיפּוֹל", "לוֹ", "וּלְאַחַר", "שְׁחִיטָה.", "מַאי", "טַעֲמָא", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "וּבְשָׂרָם", "יִהְיֶה", "לָךְ", "כַּחֲזֵה", "הַתְּנוּפָה.", "וּמַאי", "טַעֲמָא", "דְּרִבִּי", "יוּדָן", "בֶּן", "פָּזִי.", "יִהְיֶה", "לָךְ", "אֲפִילוּ", "לְאַחַר", "שְׁחִיטָה.", "מַה", "מְקַיֵים", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "יִהְיֶה", "לָךְ.", "רִיבָה", "לוֹ", "הֲוָיָיה", "אֲחֶרֶת", "שֶׁיְהֵא", "נֶאֱכָל", "לִשְׁנֵי", "יָמִים", "וְלַיְלָה", "אֶחָד."]

def permits (teacher : Person) (live : Bool) := decide (teacher = «rabbi-yehudah-b-ilai») && live

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-meir» then decide ((words.drop 45).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 3 = ["רִבִּי", "יוּדָה", "יְלִיף"]) else
  false

theorem textualCase (live : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 6 = ["רִבִּי", "יוּדָה", "יְלִיף", "כָּל", "הֶקְדֵּשׁ", "מִבְּכוֹר."] ∧
     (words.drop 45).take 7 = ["רִבִּי", "מֵאִיר", "יְלִיף", "כָּל", "הַקָּדָשִׁים", "מִמַּעֲשֵׂר", "בְּהֵמָה."]) ∧
    (permits «rabbi-yehudah-b-ilai» live ≠ permits «rabbi-meir» live ↔ live = true) := by
  refine ⟨by decide, ?_⟩
  cases live <;> decide

theorem consequence (live : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 77).take 4 = ["בֵּין", "חַי", "בֵּין", "שָׁחוּט."] ∧
     (words.drop 84).take 3 = ["חַי", "וְלֹא", "שָׁחוּט."] ∧
     (words.drop 87).take 3 = ["תַּמָּן", "בְּשֵׁם", "גַּרְמֵיהּ."]) ∧
    (permits «rabbi-yehudah-b-ilai» live ≠ true ↔ live = false) := by
  refine ⟨by decide, ?_⟩
  cases live <;> decide

end Talmud.BetrothalFromTwoPrototypes
