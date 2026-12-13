import VerifiedTalmud.Catalog
/-! 7:1:5. Rabbi Ḥiyya bar Ashi counts the utensils. The report from Rabbi Yoḥanan transmitted by Rabbi Yona excludes them. The difference matters only when the objects supply a reduction that was needed and sufficient. The restrictive measurement remains unchanged if the objects are removed. The passage gives the possibility of inadvertently moving them as a reason for caution. -/
namespace Talmud.ReducingTheWindowWithUtensils
open Catalog

def words : List String := ["מָהוּ", "לְמָעֵט", "בְּכֵלִים.", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי", "אָמַר.", "מְמָעֵטִין", "בְּכֵלִים.", "רִבִּי", "יוֹנָה", "רִבִּי", "יְצְחָק", "בַּר", "טֶבָלַיי", "אָמַר", "רִבִּי", "יוֹחָנָן.", "אֵין", "מְמָעֵטִין", "בְּכֵלִים.", "תַּמָּן", "אָמְרֵי.", "מַחֲלוֹקֶת", "רִבִּי", "חִיָיה", "רַבָּה", "וְרִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי.", "חַד", "אָמַר.", "אָסוּר.", "וְחַד", "אָמַר.", "מוּתָּר.", "מָּאן", "דָּמַר.", "אָסוּר.", "שֶׁמָּא", "יִשְׁכַּח", "וִיטַלְטְלְֶנּוּ.", "הוֹרֵי", "רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָיה", "לְמִיכְבּוֹשׁ", "עֲלוֹי", "כּוֹף."]

def reduced (allows alreadySmall enoughWithObjects : Bool) := alreadySmall || (allows && enoughWithObjects)

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 3).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yonah» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (s u : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 3).take 7 = ["רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי", "אָמַר.", "מְמָעֵטִין", "בְּכֵלִים."] ∧
     (words.drop 16).take 6 = ["אָמַר", "רִבִּי", "יוֹחָנָן.", "אֵין", "מְמָעֵטִין", "בְּכֵלִים."]) ∧
    (reduced true s u ≠ reduced false s u ↔ s = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

theorem consequence (s u : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 19).take 3 = ["אֵין", "מְמָעֵטִין", "בְּכֵלִים."] ∧
     (words.drop 41).take 3 = ["שֶׁמָּא", "יִשְׁכַּח", "וִיטַלְטְלְֶנּוּ."]) ∧
    (reduced false s u = reduced false s false ∧ reduced true s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

end Talmud.ReducingTheWindowWithUtensils
