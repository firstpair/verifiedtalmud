import VerifiedTalmud.Catalog
/-! 1:1:3. The first flag marks the lenient view in a dispute about eruvin. The second marks a view singled out by a specific ruling. The paragraph asks why a specific ruling is needed beside the general rule. The model only combines the two rules. -/
namespace Talmud.LenientEruvRule
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "רִבִּי", "חִינְנָא", "בְשֵׁם", "כַּהֲנָא.", "[אֵין]", "הֲלָכָה", "כְרִבִּי", "יוּדָה.", "דִּלֹא", "כֵן", "מָה", "אֲנָן", "אָמְרִין.", "רִבִּי", "יוּדָה", "וַחֲכָמִים", "תְּהֵא", "הֲלָכָה", "כְרִבִּי", "יוּדָה.", "אֶלָּא", "בְגִין", "דְּאָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְדִבְרֵי", "הַמֵּיקַל", "בְּהִילְכוֹת", "עֵירוּבִין.", "וְאָמַר", "רִבִּי", "נַחְמָן", "בַּר", "יִצְחָק", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְרִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "וּמַקְשִׁינָן", "עֲלֵיהּ.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְדִבְרֵי", "הַמֵּיקַל", "בְּהִילְכוֹת", "עֵירוּבִין.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְרִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "וְקַשְׁיָינָן", "עֲלֵהּ.", "סָבְרִין", "מֵימַר.", "יָחִיד", "אֶצֶל", "יָחִיד.", "הָא", "יָחִיד", "אֶצֶל", "חֲכָמִים", "לֹא.", "אָתָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְרִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "וַאֲפִילוּ", "חֲכָמִים", "הַחֲלוּקִין", "עָלָיו.", "וָכָא", "תָהֵא", "הֲלָכָה", "כְרִבִּי", "יוּדָה", "וַאֲפִילוּ", "חֲכָמִים", "הַחֲלוּקִים", "עָלָיו.", "שְׁמוּאֵל", "אָמַר.", "הֲלָכָה", "כְדִבְרֵי", "הַמֵּיקַל", "בְּעֵירוּבִין.", "אָמַר", "לֵיהּ", "רַב", "חִיָיה", "בַּר", "אַשִּׁי.", "כְּגוֹן", "הַהִיא", "דְתַנִּינָן", "תַּמָּן.", "וְכֵן", "גְּשָׁרִים", "הַמְפוּלָּשִׁין", "מְטַלְטְלִין", "תַּחְתֵּיהֶן", "בַּשַּׁבָּת.", "דִּבְרֵי", "רִבִּי", "יוּדָה.", "וַחֲכָמִים", "אוֹסְרִין.", "אָמַר", "לֵיהּ.", "לֹא", "עֵירוּבִין", "אָמַרְתִּי", "אֶלָּא", "מְחִיצוֹת.", "סָבַר", "כַּהֲנָא", "כְּהָדָא", "דִשְׁמוּאֵל.", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר.", "אֵין", "הֲלָכָה", "כְרִבִּי", "יוּדָה."]

abbrev follows (lenient named : Bool) := lenient || named

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 31).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 26).take 3 = ["יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["כְרִבִּי", "יוּדָה."]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 51).take 3 = ["יוֹחָנָן", "בֶּן", "נוּרִי."]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 34).take 5 = ["הֲלָכָה", "כְדִבְרֵי", "הַמֵּיקַל", "בְּהִילְכוֹת", "עֵירוּבִין."]) ∧
    (follows true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (l n : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 49).take 5 = ["הֲלָכָה", "כְרִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."]) ∧
    (follows l n = false ↔ l = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.LenientEruvRule
