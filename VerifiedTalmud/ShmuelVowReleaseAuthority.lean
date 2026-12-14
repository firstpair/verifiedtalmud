import VerifiedTalmud.Catalog
/-! 1:8:3. Test the two stated role requirements in the explanation transmitted by Rav Yehuda in Shmuel’s name. Other requirements for release are outside the comparison. Holding the candidate’s qualification fixed, replacing self-release by release through another changes the outcome only for a qualified sage. -/
namespace Talmud.ShmuelVowReleaseAuthority
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "אַרְבָּעָה", "נְדָרִים", "הִתִּירוּ", "חֲכָמִים.", "וְכָל", "הַנְּדָרִים", "לֹא", "חֲכָמִים", "הֵם", "שֶׁהֶן", "מַתִּירִין.", "כָּתוּב", "וַיְדַבֵּר", "מֹשֶׁה", "אֶל", "רָאשֵׁי", "הַמַּטּוֹת", "לִבְנֵי", "יִשְׂרָאֵל.", "תָּלָה", "הַפָּרָשָׁה", "בְּרָאשֵׁי", "הַמַּטּוֹת", "שֶׁיְּהוּ", "מַתִּירִין", "לָהֶן", "אֶת", "נִדְרֵיהֶן.", "רַב", "יְהוּדָה", "בֵשֵׁם", "שְׁמוּאֵל.", "כָּתוּב", "לֹא", "יַחֵל", "דְּבָרוֹ.", "הוּא", "אֵינוֹ", "מוֹחֵל", "דְּבָרוֹ.", "אַחֵר", "הוּא", "שֶׁעוֹשֶׂה", "דְבָרוֹ", "חוּלִין.", "וְאֵי", "זֶה", "זֶה.", "זֶה", "חָכָם", "שֶׁהוּא", "מַתִּיר", "לוֹ", "אֶת", "נִדְרוֹ."]

abbrev release (sage speaker : Bool) := sage && !speaker

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 15).take 1 = ["מֹשֶׁה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 1 = ["יְהוּדָה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 1 = ["שְׁמוּאֵל."]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 5 = ["וַיְדַבֵּר", "מֹשֶׁה", "אֶל", "רָאשֵׁי", "הַמַּטּוֹת"] ∧
     (words.drop 38).take 4 = ["הוּא", "אֵינוֹ", "מוֹחֵל", "דְּבָרוֹ."] ∧
     (words.drop 50).take 7 = ["זֶה", "חָכָם", "שֶׁהוּא", "מַתִּיר", "לוֹ", "אֶת", "נִדְרוֹ."]) ∧
    (release s p = true ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 4 = ["רַב", "יְהוּדָה", "בֵשֵׁם", "שְׁמוּאֵל."] ∧
     (words.drop 42).take 5 = ["אַחֵר", "הוּא", "שֶׁעוֹשֶׂה", "דְבָרוֹ", "חוּלִין."]) ∧
    (release s true ≠ release s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShmuelVowReleaseAuthority
