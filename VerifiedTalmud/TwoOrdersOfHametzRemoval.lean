import VerifiedTalmud.Catalog
/-! 2:1:16. The order attributed to Rabbi Yehuda and the reverse order agree on permission at either stage exactly when the method is burning. For another method the first version permits removal before the appointed time and the second permits it once that time arrives. Reversing the time reverses the rule. -/
namespace Talmud.TwoOrdersOfHametzRemoval
open Catalog

def words : List String := ["תַּנֵּי.", "עַד", "שֶׁלֹּא", "הִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בְכָל", "דָּבָר.", "מִשֶּׁהִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בִשְׂרֵיפָה.", "וְאַתְיָא", "כְרִבִּי", "יוּדָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "עַד", "שֶׁלֹּא", "הִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בִשְׂרֵיפָה.", "מִשֶּׁהִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בְכָל", "דָּבָר.", "וְאַתְיָא", "כְרַבָּנִין.", "רִבִּי", "אוֹמֵר.", "תַּשְׁבִּיתוּ", "שְּׂאוֹר", "מִבָּתֵּיכֶם.", "דָּבָר", "שֶׁהוּא", "בַּל", "יֵרָאֶה", "וּבַל", "יִמָּצֵא.", "וְאֵי", "זֶה.", "זֶה", "בִשְׂרֵיפָה.", "רִבִּי", "יִרְמְיָה", "בָעֵי.", "פֶּטֶר", "חֲמוֹר", "שֶׁהֵמִית", "בַּמֶּה", "הִיא", "מִיתָתוֹ.", "בָּעֲרִיפָה", "[אוֹ]", "בִסְקִילָה.", "רִבִּי", "בִּנְיָמִן", "בַּר", "לֵוִי", "שָׁאַל.", "חַלּוֹת", "תּוֹדָה", "שֶׁנַּעֲשׂוּ", "נוֹתָר.", "נֵימַר.", "אִם", "נַעֲשׂוּ", "נוֹתָר", "עַד", "שֶׁלֹּא", "הִגִּיעַ", "זְמַן", "בִּיעוּרָן.", "אַתְּ", "מְבַעֲרָן", "בְכָל", "דָּבָר.", "מִשֶּׁהִגִּיעַ", "זְמַן", "בִּיעוּרָן", "אַתְּ", "מְבַעֲרָן", "בִשְׂרֵיפָה."]

def firstRule (due burning : Bool) := !due || burning
def secondRule (due burning : Bool) := due || burning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["כְרִבִּי", "יוּדָה."]) else
  false

theorem textualCase (d b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 15 = ["עַד", "שֶׁלֹּא", "הִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בְכָל", "דָּבָר.", "מִשֶּׁהִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בִשְׂרֵיפָה."] ∧
     (words.drop 22).take 15 = ["עַד", "שֶׁלֹּא", "הִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בִשְׂרֵיפָה.", "מִשֶּׁהִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בְכָל", "דָּבָר."]) ∧
    (firstRule d b = secondRule d b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["מִשֶּׁהִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בִשְׂרֵיפָה."] ∧
     (words.drop 30).take 7 = ["מִשֶּׁהִגִּיעַ", "זְמַן", "בִּיעוּרוֹ", "אַתְּ", "מְבַעֲרוֹ", "בְכָל", "דָּבָר."]) ∧
    (firstRule d false = secondRule (!d) false ∧ firstRule d false ≠ secondRule d false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoOrdersOfHametzRemoval
