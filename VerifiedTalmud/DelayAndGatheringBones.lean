import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6:9:1, 6:9:4–5. For a delay to obtain a coffin and shrouds in honor of the deceased, the stated overnight prohibition is not violated. Compare only this purpose with ordinary delay. Following Nikomachos, impose no further minimum on an actual collection after the flesh is gone. The Caesarean reading permits words of praise while excluding the listed formal mourning rites. -/
namespace Talmud.DelayAndGatheringBones
open Catalog

def paragraph1 : List String := ["משנה:", "וְלֹא", "זוֹ", "בִלְבַד", "אֶלָּא", "כָּל", "הַמֵּלִין", "אֶת", "מֵתוֹ", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה.", "הֵלִינוּ", "לִכְבוֹדוֹ", "לְהָבִיא", "לוֹ", "אָרוֹן", "וְתַכְרִיכִין", "אֵינוֹ", "עוֹבֵר", "עָלָיו", "בְּלֹא", "תַעֲשֶׂה.", "וְלֹא", "הָיוּ", "קוֹבְרִין", "אוֹתוֹ", "בְּקִבְרוֹת", "אֲבוֹתֵיהֶן.", "אֶלָּא", "שְׁנֵי", "קְבָרוֹת", "הָיוּ", "מְתוּקָּנִין", "לְבֵית", "דִּין", "אֶחָד", "לַנִּסְקָלִין", "וְלַנִּשְׂרָפִין", "וְאֶחָד", "לַנֶּהֱרָגִין", "וְלַנֶּחֱנָקִין:"]
def paragraph4 : List String := ["תַּנֵּי.", "לִיקּוּטֵי", "עֲצָמוֹת", "כִּשְׁמוּעָן.", "אֵי", "זֶהוּ", "לִיקּוּט", "עֲצָמוֹת.", "הַמְלַקֵּט", "עֶצֶם", "עֶצֶם", "מִשֶּׁיִתְאַכֵּל", "הַבָּשָׂר."]
def paragraph5 : List String := ["תַּנֵּי.", "לִיקּוּט", "עֲצָמוֹת", "אֵין", "אוֹמְרִים", "עֲלֵיהֶן", "קִינִּים", "וָנֶהִי", "וְלֹא", "בִרְכַת", "אֲבֵלִים", "וְלֹא", "תַנְחוּמֵי", "אֲבֵלִים.", "אֵילּוּ", "הֵן", "בִּרְכַת", "אֲבֵילִים.", "שֶׁאוֹמְרִים", "בְּבֵית", "הַכְּנֶסֶת.", "אֵילּוּ", "הֵן", "תָּנְחוּמֵי", "אֲבֵילִים.", "שֶׁהֵן", "אוֹמְרִים", "בַּשּׁוּרָה.", "תַּנֵּי.", "אֲבָל", "אוֹמְרִים", "עֲלֵיהֶן", "דְּבָרִים.", "מָה", "הֵן", "דְּבָרִים.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "קִילּוּסִין."]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph5
def context6s9p3 : List String := ["אָמַר", "רִבִּי", "חַגַּיי.", "והוּא", "שֶׁשָׁמַע", "לְמָחָר.", "אֲבָל", "בּוֹ", "בַיּוֹם", "יֵשׁ", "שְׁמוּעָה", "לְלִיקּוּט", "עֲצָמוֹת.", "תַּנֵּי", "נִיקוֹמַכֵי", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "אֵין", "שִׁיעוּר", "לְלִיקּוּט", "עֲצָמוֹת.", "רִבִּי", "מָנִי", "הוֹרֵי", "לְרִבִּי", "לָא", "דְכֻפְרָא", "לִקְרוֹעַ", "וּלְהִתְאַבֵּל", "כְּרִבִּי", "אָחָא", "וְלֹא", "לִיטַּמּוֹת", "כְּרִבִּי", "יוֹסֵי."]
def delay (overnight honor : Bool) := overnight && !honor
def gathering (decayed : Bool) (bones : Nat) := decayed && decide (0 < bones)
def wordsAllowed (praise ritual : Bool) := praise && !ritual
def inPassage (p : Person) : Bool :=
  if p = «nikomachos-gathering-bones» then decide ((context6s9p3.drop 13).take 2 = ["תַּנֵּי", "נִיקוֹמַכֵי"]) else
  false

theorem delayForHonor (late : Bool) :
    ((words.drop 12).take 6 = ["הֵלִינוּ", "לִכְבוֹדוֹ", "לְהָבִיא", "לוֹ", "אָרוֹן", "וְתַכְרִיכִין"]) ∧
    (delay late true = false ∧ delay late false = late) := by
  refine ⟨by decide, ?_⟩
  cases late <;> decide

theorem collection (n : Nat) :
    (inPassage «nikomachos-gathering-bones» = true ∧
     (words.drop 50).take 5 = ["הַמְלַקֵּט", "עֶצֶם", "עֶצֶם", "מִשֶּׁיִתְאַכֵּל", "הַבָּשָׂר."] ∧
     (words.drop 91).take 4 = ["רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "קִילּוּסִין."]) ∧
    (((context6s9p3.drop 18).take 4 = ["אֵין", "שִׁיעוּר", "לְלִיקּוּט", "עֲצָמוֹת."]) ∧ (gathering true (n+1) = true ∧ wordsAllowed true false = true ∧ wordsAllowed true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [gathering, wordsAllowed]

end Talmud.DelayAndGatheringBones
