import VerifiedTalmud.Catalog
/-! 10:4:4–5. Sometimes the Sages are displeased with him, sometimes he is handed over to the formula “He who exacted payment”. Rabbi Ḥiyya, who reports in Rabbi Yoḥanan’s name, is taken as Rabbi Ḥiyya bar Abba. A true flag marks a ring, which stays as it is; a gold coin, whose value changes, is the other case. -/
namespace Talmud.PledgeOfRingOrGold
open Catalog

def paragraph4 : List String := ["רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אָמַר", "הַנּוֹשֵׂא", "וְהַנּוֹתֵן", "בִּדְבָרִים", "זִמְנִיין", "דְּאַתְּ", "אָמַר", "אֵין", "רוּחַ", "חֲכָמִים", "נוֹחָה", "הִימֶּינּוּ.", "וְזִימְנִין", "דְּאַתְּ", "אָמַר", "אֵין", "מוֹסְרִין", "אוֹתוֹ", "אֶלָּא", "לְמִי", "שֶׁפָּרַע."]
def paragraph5 : List String := ["רִבִּי", "זְעִירָא", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַנּוֹתֵן", "עֵירָבוֹן", "טַבַּעַת", "לַחֲבֵירוֹ", "וּבִיקֵּשׁ", "לַחֲזוֹר", "בּוֹ", "חוֹזֵר", "בּוֹ.", "רִבִּי", "זְעִירָא", "בָּעָא", "קוֹמֵי", "רִבִּי", "אַבָּהוּ", "זָהוּב", "אָמַר", "לֵיהּ", "טַבַּעַת.", "מַה", "בֵּין", "זָהוּב", "וּמַה", "בֵּין", "טַבַּעַת.", "זָהוּב", "דַּרְכּוֹ", "לְהִשְׁתַּנּוֹת", "טַבַּעַת", "בְּעֵיינָהּ", "הוּא."]

def words : List String := paragraph4 ++ paragraph5
abbrev mayRetract (pledgeIsRing : Bool) := pledgeIsRing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 1 = ["חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוֹחָנָן"]) else
  if p = «rav-zera» then decide ((words.drop 27).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 29).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 8 = ["זִמְנִיין", "דְּאַתְּ", "אָמַר", "אֵין", "רוּחַ", "חֲכָמִים", "נוֹחָה", "הִימֶּינּוּ."] ∧
     (words.drop 17).take 9 = ["וְזִימְנִין", "דְּאַתְּ", "אָמַר", "אֵין", "מוֹסְרִין", "אוֹתוֹ", "אֶלָּא", "לְמִי", "שֶׁפָּרַע."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 33).take 9 = ["הַנּוֹתֵן", "עֵירָבוֹן", "טַבַּעַת", "לַחֲבֵירוֹ", "וּבִיקֵּשׁ", "לַחֲזוֹר", "בּוֹ", "חוֹזֵר", "בּוֹ."] ∧
     (words.drop 49).take 3 = ["אָמַר", "לֵיהּ", "טַבַּעַת."]) ∧
    (mayRetract r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PledgeOfRingOrGold
