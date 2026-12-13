import VerifiedTalmud.Catalog
/-! 3:1:3. Restrict the comparison to the qualifications listed here. The extra condition of being edible raw distinguishes the two rules only for an item other than water or salt that cannot be eaten as it is. Changing just raw edibility leaves the stated eruv test fixed. The purchase test changes exactly among items passing the eruv test. -/
namespace Talmud.AkivaAndTheTwoExceptionsForWaterAndSalt
open Catalog

def words : List String := ["תַּנִּינָן", "תְּרֵין", "כְּלָלִין", "וְלָא", "דָמְיָין", "חַד", "לְחַד.", "בַּכֹּל", "מְעָרְבִין", "וּמִשְׁתַּתְּפִין", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח.", "בֵּין", "בְּדָבָר", "שֶׁהוּא", "נֶאֱכַל", "חַי", "כְּמוֹת", "שֶׁהוּא.", "בֵּין", "בְּדָבָר", "שֶׁאֵינוֹ", "נֶאֱכַל", "חַי", "כְּמוֹת", "שֶׁהוּא.", "וְהַכֹּל", "נַלְקָח", "בְּכֶסֶף", "מַעֲשֵׂר", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח.", "וּבִלְבַד", "דָּבָר", "שֶׁהוּא", "נֶאֱכַל", "חַי", "כְּמוֹת", "שֶׁהוּא.", "בַּכֹּל", "מְעָרְבִין", "וּמִשְׁתַּתְּפִין", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח.", "בֵּין", "כְּרִבִּי", "עֲקִיבָה", "בֵּין", "כְּרִבִּי", "יִשְׁמָעֵאל.", "וְהַכֹּל", "נִלִקָח", "בְּכֶסֶף", "מַעֲשֵׂר", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח.", "כְּרִבִּי", "עֲקִיבָה.", "בְּרַם", "כְּרִבִּי", "יִשְׁמָעֵאל."]

def eruv (water salt : Bool) := !water && !salt
def tithe (water salt raw : Bool) := eruv water salt && raw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 54).take 2 = ["כְּרִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 57).take 2 = ["כְּרִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (w s r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 8 = ["בַּכֹּל", "מְעָרְבִין", "וּמִשְׁתַּתְּפִין", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח."] ∧
     (words.drop 29).take 9 = ["וְהַכֹּל", "נַלְקָח", "בְּכֶסֶף", "מַעֲשֵׂר", "חוּץ", "מִן", "הַמַּיִם", "וּמִן", "הַמֶּלַח."] ∧
     (words.drop 38).take 7 = ["וּבִלְבַד", "דָּבָר", "שֶׁהוּא", "נֶאֱכַל", "חַי", "כְּמוֹת", "שֶׁהוּא."]) ∧
    (eruv w s ≠ tithe w s r ↔ w = false ∧ s = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> cases r <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 7 = ["בֵּין", "בְּדָבָר", "שֶׁאֵינוֹ", "נֶאֱכַל", "חַי", "כְּמוֹת", "שֶׁהוּא."] ∧
     (words.drop 53).take 6 = ["בֵּין", "כְּרִבִּי", "עֲקִיבָה", "בֵּין", "כְּרִבִּי", "יִשְׁמָעֵאל."]) ∧
    (eruv w s = true ↔ tithe w s false ≠ tithe w s true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.AkivaAndTheTwoExceptionsForWaterAndSalt
