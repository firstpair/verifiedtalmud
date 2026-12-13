import VerifiedTalmud.Catalog
/-! 8:8:5. The order of the request, discovery of death and decision to attend to the deceased is strict. The narrative places discovery of the purse after the decision to attend to the dead and before the reported teaching. This checks narrative order alone. -/
namespace Talmud.TiberiasDelayedCharity
open Catalog

def words : List String := ["דֵּלֹּמָא", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "עָלוּן", "מִיסְחֵי", "בְּהָדֵין", "דֵּימוֹסִין", "דְּטִיבֵּרִיָּא", "פְּגַע", "בּוֹן", "חַד", "מִסְכֵּן", "אֲמַר", "לוֹן", "זָכִין", "בִּי", "אָמְרוּ", "לֵיהּ", "מִי", "חָזְרוּן", "מִי", "חָזְרוּן.", "אַשְׁכְּחוּנֵיהּ", "מִית.", "אָמְרוּ", "הוֹאִיל", "וְלָא", "זְכִינָן", "בֵּיהּ", "[בְּחַיּוֹי]", "נִיטְפַּל", "בֵּיהּ", "בְּמִיתוּתֵיהּ.", "כִּי", "מִיטְפְּלוּן", "בֵּיהּ", "אַשְׁכְּחוּן", "כִּיס", "דֵּינַרָיָא", "תְּלוּ", "בֵיהּ.", "אָמְרוּ", "הָדָא", "דְּאָמַר", "רִבִּי", "אַבָּהוּ", "אָמַר", "רִבִּי", "לָעְזָר", "צְרִיכִין", "אָנוּ", "לְהַחֲזִיק", "טוֹבָה", "לָרַמָּאִין", "שֶׁבָּהֶן", "שֶׁאִילּוּלֵא", "הָרַמָּאִין", "שֶׁבָּהֶן", "הָיָה", "אֶחָד", "מֵהֶן", "תּוֹבֵעַ", "צְדָקָה", "מִן", "הָאָדָם", "וְלֹא", "נוֹתֵן", "לֹו", "מִיַּד", "הָיָה", "נֶעֱנַשׁ."]

def events : List Nat := [18, 26, 34, 41, 53]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-abahu» then decide ((words.drop 48).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 51).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 18).take 2 = ["זָכִין", "בִּי"] ∧
     (words.drop 26).take 2 = ["אַשְׁכְּחוּנֵיהּ", "מִית."] ∧
     (words.drop 34).take 3 = ["נִיטְפַּל", "בֵּיהּ", "בְּמִיתוּתֵיהּ."]) ∧
    ((events.take 3).Pairwise (· < ·) ∧ (events.take 3).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 41).take 2 = ["כִּיס", "דֵּינַרָיָא"] ∧
     (words.drop 53).take 5 = ["צְרִיכִין", "אָנוּ", "לְהַחֲזִיק", "טוֹבָה", "לָרַמָּאִין"]) ∧
    ((events.drop 2).Pairwise (· < ·) ∧ (events.drop 2).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TiberiasDelayedCharity
