import VerifiedTalmud.Catalog
/-! 1:1:23. Fix the other end of the Sages’ arrangement in Hiyya’s teaching. Jeremiah presented the hinge criterion to Zeira. Hinge readiness means that only the door is missing. Treat a reed on either side with a cord above as the second test. Compare the stated criteria without assuming physical independence. -/
namespace Talmud.HingesOrReedsForADoorFrame
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "חִיָיה.", "כֵּיצַד", "מַתִּירִין", "רְשׁוּת", "הָרַבִּים.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "לֶחִי", "מִיכָּן", "וְלֶחִי", "מִיכָּן.", "קוֹרָה", "מִיכָּן", "וְקוֹרָה", "מִיכָּן.", "וַחֲכָמִים", "אוֹמְרִים.", "לֶחִי", "וְקוֹרָה", "מִיכָּן", "וְעוֹשֶׂה", "צוּרַת", "פֶּתַח", "מִיכָּן.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "צִיר", "וּבֶן", "צִיר", "לֹא", "יְהֵא", "מְחוּסַּר", "אֶלָּא", "דֶלֶת.", "אָמְרָהּ", "רִבִּי", "יִרְמְיָה", "קוֹמֵי", "רִבִּי", "זְעִירָה.", "אָמַר", "לֵיהּ.", "וּמַה", "בְיָדָךְ.", "רִבִּי", "אִילָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "צוּרַת", "הַפֶּתַח", "שֶׁאָמְרוּ", "קָנֶה", "מִיכָּן", "וְקָנֶה", "מִיכָּן", "וְגָמִי", "עַל", "גַּבֵּיהֶן.", "אָמַר", "רִבִּי", "יוֹסֵה.", "רַבָּנִין", "דְּהָכָא", "כְדַעְתּוֹן", "וְרַבָּנִין", "דְּתַמָּן", "כְדַעְתּוֹן.", "רַבָּנִין", "דְּתַמָּן", "דְּאִינּוּן", "אָמְרִין.", "צוּרַת", "הַפֶּתַח", "שֶׁאָמְרוּ.", "קָנֶה", "מִיכָּן", "וְקָנֶה", "מִיכָּן", "וּגְמִיָיא", "עַל", "גַּבֵּיהֶן.", "וְאִינּוּן", "אָמְרִין.", "לֵית", "כֵּן.", "וְרַבָּנִן", "דְּהָכָא", "דְּאִינּוּן", "אָמְרִין.", "צִיר", "וּבֶן", "צִיר", "לֹא", "יְהֵא", "מְחוּסַּר", "אֶלָּא", "דֶּלֶת.", "וְאִינּוּן", "אָמְרִין.", "דְּאִית", "כֵּן."]

abbrev frame (hingeView hingeReady reedsCord : Bool) := if hingeView then hingeReady else reedsCord

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רִבִּי", "חִיָיה."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 27).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 30).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «rav-zera» then decide ((words.drop 47).take 2 = ["רִבִּי", "זְעִירָה."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 53).take 2 = ["רִבִּי", "אִילָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 56).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 9 = ["וַחֲכָמִים", "אוֹמְרִים.", "לֶחִי", "וְקוֹרָה", "מִיכָּן", "וְעוֹשֶׂה", "צוּרַת", "פֶּתַח", "מִיכָּן."] ∧
     (words.drop 35).take 8 = ["צִיר", "וּבֶן", "צִיר", "לֹא", "יְהֵא", "מְחוּסַּר", "אֶלָּא", "דֶלֶת."]) ∧
    (frame true h r = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (h r : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 15 = ["רִבִּי", "אִילָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "צוּרַת", "הַפֶּתַח", "שֶׁאָמְרוּ", "קָנֶה", "מִיכָּן", "וְקָנֶה", "מִיכָּן", "וְגָמִי", "עַל", "גַּבֵּיהֶן."]) ∧
    (frame true h r ≠ frame false h r ↔ h ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.HingesOrReedsForADoorFrame
