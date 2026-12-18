import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:8. Count distinct days belonging to either interval. A possible overlap cannot exceed Miriam’s seven days. This calculation does not assert an overlap in the narrative. The arithmetic distinguishes a sum of durations from a count of distinct days. Neither the journey nor the preceding month enters this subtotal. -/
namespace Talmud.MiriamScoutIntervals
open Catalog

def words : List String := ["הָדָא", "הִיא", "דִכְתִיב", "וַיְהִי", "בַּשָּׁנָה", "הַשֵּׁינִית", "בַּחוֹדֶשׁ", "הַשֵּׁינִי", "בְּעֶשְׂרִים", "בַּחוֹדֶשׁ", "וגו׳.", "וְכָתוּב", "וַיִּסְעוּ", "מֵהַר", "יי", "דֶּרֶךְ", "שְׁלשֶׁת", "יָמִים.", "רִבִּי", "זְכַרְיָה", "חַתְנֵיהּ", "דְּרִבִּי", "לֵוִי.", "לְאִילֵּין", "טַלְיָיא", "דְמִיתְפַּנֵּיי", "מִן", "סִיפְרָא", "וְנַפֵקוּן", "לוֹן", "[בכ]פָרֵיי.", "בּוֹ", "בַיּוֹם", "נִתְאַווּ", "תַאֲוָה.", "עַד", "חוֹדֶשׁ", "יָמִים", "עַד", "אֲשֶׁר", "יֵצֵא", "מֵאַפְּכֶם.", "וּבְשִׁבְעַת", "יְמֵי", "מִרְיָם.", "וַתִּסָּגֵר", "מִרְיָם", "מִחוּץ", "לַמַּחֲנֶה.", "וּבְאַרְבָּעִים", "יוֹם", "שֶׁל", "מְרַגְּלִים.", "וַיָּשׁוּבוּ", "מִתּוּר", "הָאָרֶץ", "מִקֵּץ", "אַרְבָּעִים", "יוֹם.", "וַיֵּלְכוּ", "וַיָּבוֹאוּ", "אֶל", "מֹשֶׁה", "וְאֶל", "אַהֲרֹן", "וגו׳.", "אֲתוֹן", "אַשְׁכְּחִינוֹן", "עֲסִיקִין", "בְּהִילְכוֹת", "חַלָּה", "וְעָרְלָה.", "אָמְרוּ", "לָהֶן.", "לָאָרֶץ", "אֵין", "אַתֶּם", "נִכְנָסִין", "וְאַתֶּם", "עֲסוּקִין", "בְּהִילְכוֹת", "חַלָּה", "וְעָרְלָה.", "מִיַּד", "וַתִּשָּׂא", "כָּל", "הָעֵדָה", "וַיִּתְּנוּ", "אֶת", "קוֹלָם", "וַיִּבְכּוּ", "הָעָם", "בַּלַּיְלָה", "הוּא.", "אָמַר", "לָהֶן.", "אַתֶּם", "בְּכִיתֶם", "לְפָנַי", "בְכִיָיה", "שֶׁלְתִּפְלוּת.", "חַיַּי.", "עֲתִידִין", "אַתֶּם", "לִבְכּוֹת", "בְּכִיָיה", "שֶׁלְמַמָּשׁ.", "בָּכֹה", "תִבְכֶּה", "בַּלַּיְלָה.", "תַּנֵי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "כָּתוּב", "וַיִּשְׁמַע", "מֹשֶׁה", "אֶת", "הָעָם", "בּוֹכֶה", "לְמִשְׁפְּחוֹתָיו", "וגו׳.", "עַל", "שֵׁשׁ", "עֲרָיוֹת", "שֶׁאָסַר", "לָהֶן", "מֹשֶׁה."]

def elapsed (overlap : Nat) := 7 + 40 - overlap

def inPassage (p : Person) : Bool :=
  if p = «miriam» then decide ((words.drop 46).take 1 = ["מִרְיָם"]) else
  if p = «moses» then decide ((words.drop 62).take 1 = ["מֹשֶׁה"]) else
  if p = «aaron» then decide ((words.drop 64).take 1 = ["אַהֲרֹן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-zachariah-the-son-in-law-of-rebbi-levi» then decide ((words.drop 18).take 5 = ["רִבִּי", "זְכַרְיָה", "חַתְנֵיהּ", "דְּרִבִּי", "לֵוִי."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 111).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  false

theorem textualCase (overlap : Nat) :
    (participant «rebbi-zachariah-the-son-in-law-of-rebbi-levi» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 42).take 3 = ["וּבְשִׁבְעַת", "יְמֵי", "מִרְיָם."] ∧
     (words.drop 49).take 4 = ["וּבְאַרְבָּעִים", "יוֹם", "שֶׁל", "מְרַגְּלִים."]) ∧
    (overlap ≤ 7 → 40 ≤ elapsed overlap ∧ elapsed overlap ≤ 47)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

theorem consequence (overlap : Nat) :
    (participant «rebbi-zachariah-the-son-in-law-of-rebbi-levi» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 45).take 4 = ["וַתִּסָּגֵר", "מִרְיָם", "מִחוּץ", "לַמַּחֲנֶה."] ∧
     (words.drop 56).take 3 = ["מִקֵּץ", "אַרְבָּעִים", "יוֹם."] ∧
     (words.drop 61).take 4 = ["אֶל", "מֹשֶׁה", "וְאֶל", "אַהֲרֹן"]) ∧
    (elapsed overlap = 47 ↔ overlap = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

end Talmud.MiriamScoutIntervals
