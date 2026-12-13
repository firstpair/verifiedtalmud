import VerifiedTalmud.Catalog
/-! 1:2:7. Rabbi Yose son of Rabbi Avun reports a daily routine for the High Priest. Rabbi Ukva restricts it to Shabbat and festivals. A day distinguishes the reports exactly when it is neither. Under Rabbi Ukva’s restriction, marking an additional festival changes the schedule precisely on a day that was not already Shabbat. Both descriptions together still designate one day. -/
namespace Talmud.HighPriestsTwoSchedules
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "בְּכָל", "יוֹם", "כֹּהֵן", "גָּדוֹל", "מִתְלַבֵּשׁ", "בְּכֵלָיו", "וּבָא", "וּמַקְרִיב", "תָּמִיד", "שֶׁלְשַׁחַר.", "אִם", "יֵשׁ", "שָׁם", "נְדָרִים", "וּנְדָבוֹת", "הוּא", "מַקְרִיבָן", "וְהוֹלֵךְ", "בְּתוֹךְ", "בֵּיתוֹ", "וּבָא", "וּמַקְרִיב", "תָּמִיד", "שֶׁלְּבֵין", "הָעַרְבָּיִם", "וּבָא", "וְלָן", "בִּלִישְׁכַּת", "פַּלְהֶדְרִין.", "רִבִּי", "עוּקְּבָּה", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "לֹא", "הָיָה", "עוֹשֶׁה", "כֵן", "אֶלָּא", "בַשַּׁבָּתוֹת", "וּבְיָמִים", "טוֹבִים."]

def schedule (daily sabbath festival : Bool) := daily || sabbath || festival

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rebbi-uqba» then decide ((words.drop 38).take 2 = ["רִבִּי", "עוּקְּבָּה"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rebbi-uqba» = true ∧
     (words.drop 9).take 6 = ["בְּכָל", "יוֹם", "כֹּהֵן", "גָּדוֹל", "מִתְלַבֵּשׁ", "בְּכֵלָיו"] ∧
     (words.drop 45).take 8 = ["לֹא", "הָיָה", "עוֹשֶׁה", "כֵן", "אֶלָּא", "בַשַּׁבָּתוֹת", "וּבְיָמִים", "טוֹבִים."]) ∧
    (schedule true s f ≠ schedule false s f ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rebbi-uqba» = true ∧
     (words.drop 38).take 7 = ["רִבִּי", "עוּקְּבָּה", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."] ∧
     (words.drop 45).take 8 = ["לֹא", "הָיָה", "עוֹשֶׁה", "כֵן", "אֶלָּא", "בַשַּׁבָּתוֹת", "וּבְיָמִים", "טוֹבִים."]) ∧
    (schedule false s false ≠ schedule false s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HighPriestsTwoSchedules
