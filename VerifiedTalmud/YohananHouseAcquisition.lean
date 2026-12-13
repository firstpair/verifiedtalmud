import VerifiedTalmud.Catalog
/-! 9:3:2. Compare acquisition by the house alone for this detached produce. The other possible means of acquisition are outside the test. Use the assumption about mistaken ownership given in this case. Outside means that this particular house cannot acquire by location. -/
namespace Talmud.YohananHouseAcquisition
open Catalog

def words : List String := ["הלכה:", "הִנִּיחַ", "פֵּירוֹת", "תְּלוּשִׁין", "כול׳.", "רַב", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "תְּרֵיהוֹן", "אָמְרִין.", "בִּצְבוּרִין", "בְּסוּרְקִי.", "אֲבָל", "אִם", "צְבָרָן", "בְּבֵיתוֹ", "זָכָה", "לוֹ", "בֵיתוֹ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "וַאֲפִילוּ", "צְבוּרִין", "בְּתוֹךְ", "בֵּיתוֹ", "לֹא", "זָכָה", "לוֹ", "בֵיתוֹ.", "דַּהֲוָה", "סְבַר", "דְּאִינּוּן", "דִּידֵּהּ", "וְלֵית", "אִינּוּן", "דִּידֵּהּ.", "וַאֲתֵי", "בַעַל", "הַבַּיִת", "זָכָה", "בְּפֵירוֹתָיו", "בַּשְּׁבִיעִית.", "רִבִּי", "יִרְמְיָה", "סְבַר", "מֵימַר.", "מִשֶּׁיִּתְּנֵם", "לְתוֹךְ", "כֵּילָיו.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אֲפִילוּ", "נְתָנָן", "לְתוֹךְ", "כֵּלָיו", "לֹא", "זָכָה", "בָהֶן.", "דַּהֲוָה", "סְבַר", "מֵימַר", "דְּאִינּוּן", "דִּידֵּיהּ", "וְלֵית", "אִינּוּן", "דִּידֵּהּ."]

def byHouse (p : Person) (inside : Bool) := inside = true ∧ (p = «rav» ∨ p = «rabbi-shimon-b-lakish»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רַב"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 1 = ["לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["רַב", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"] ∧
     (words.drop 14).take 7 = ["אֲבָל", "אִם", "צְבָרָן", "בְּבֵיתוֹ", "זָכָה", "לוֹ", "בֵיתוֹ."] ∧
     (words.drop 21).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) ∧
    (byHouse «rav» b ↔ byHouse «rabbi-shimon-b-lakish» b) := by
  refine ⟨by decide, ?_⟩
  simp [byHouse]

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 8 = ["וַאֲפִילוּ", "צְבוּרִין", "בְּתוֹךְ", "בֵּיתוֹ", "לֹא", "זָכָה", "לוֹ", "בֵיתוֹ."] ∧
     (words.drop 32).take 4 = ["דַּהֲוָה", "סְבַר", "דְּאִינּוּן", "דִּידֵּהּ"]) ∧
    ((byHouse «rav» b ∧ ¬ byHouse «rabbi-yochanan-b-napacha» b) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> simp [byHouse] <;> decide

end Talmud.YohananHouseAcquisition
