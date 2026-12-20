import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:6:1, 8:6:2. Index elapsed months from Tishri at zero. In the stated intercalary case the first Adar has index five. Yehuda’s sign for the second Adar in a document marks a distinct month. Take a whole-year vow preceding intercalation in the case reported by Abin from Ila. With zero-based counting the thirteenth month is Elul. A twelve-month cutoff would omit precisely that month. -/
namespace Talmud.ElulAfterIntercalation
open Catalog

def paragraph1 : List String := ["משנה:", "קוֹנָם", "יַיִן", "שֶׁאֵינִי", "טוֹעֵם", "הַשָּׁנָה", "נִתְעַבְּרָה", "הַשָּׁנָה", "אָסוּר", "בָּהּ", "וּבְעִיבּוּרָהּ.", "עַד", "רֹאשׁ", "אֲדָר", "עַד", "רֹאשׁ", "אֲדָר", "הָרִאשׁוֹן.", "עַד", "סוֹף", "אֲדָר", "עַד", "סוֹף", "אֲדָר", "הָרִאשׁוֹן."]
def paragraph2 : List String := ["הלכה:", "הָדָא", "אָמְרָה.", "נִיסַן", "רֹאשׁ", "הַשָּׁנָה", "לִנְדָרִים.", "תִּשְׁרֵי", "רֹאשׁ", "הַשָּׁנָה", "לִנְדָרִים.", "שֶׁלֹֹּא", "תֹאמַר.", "יַעֲלֶה", "רֹאשׁ", "חוֹדֶשׁ", "אֲדָר", "תַּחַת", "אֶלּוּל", "וִיהֵא", "מוּתָּר", "בְּאֶלּוּל.", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר", "אָסוּר", "בָּהּ", "וּבְעִיבּוּרָהּ."]
def context8s6p3 : List String := ["רִבִּי", "אָבִין", "בְּשֵׁם", "רִבִּי", "אִילָא.", "וְהוּא", "שֶׁנָּדַר", "וְאַחַר", "כֵּן", "עִיבְּרוּ.", "אֲבָל", "אִם", "עִיבְּרוּ", "וְאַחַר", "כֵּן", "נָדַר", "לֹא", "בְדָא.", "לְעִנְיָין", "שְׂכַר", "בָּתִּים", "לֹא", "שַׁנְיָיא.", "זֶה", "אוֹמֵר.", "אֲדָר", "הָרִאשׁוֹן.", "וְזֶה", "אוֹמֵר.", "אֲדָר", "הַשֵּׁינִי.", "יְחַלְּקוּ", "חֹדֶשׁ", "הָעִיבּוּר.", "אִיתָא", "חֲמִי.", "לִנְדָרִים", "לֵית", "אַתְּ", "חָשֵׁישׁ", "וּלְמָמוֹן", "אַתְּ", "חָשֵׁשׁ.", "אָמַר", "רִבִּי", "הִילָא.", "וְהֵן", "שֶׁעִיבְּרוּ", "וְאַחַר", "כָּךְ", "הִשְׂכִּיר.", "אֲבָל", "הִשְׂכִּיר", "וְאַחַר", "כָּךְ", "עִיבְּרוּ", "לֹא", "בְדָא.", "וּלְעִנְיָין", "שְׁטָרוֹת", "כּוֹתְבִין", "בָּאֲדָר", "הָרִאשׁוֹן", "וּבְאֲדָר", "הַשֵּׁינִי.", "אְלָּא", "שֶׁכּוֹתְבִין", "אֲדָר", "הַשֵּׁינִי.", "תִּינְיָין.", "רִבִּי", "יוּדָה", "אוֹמֵר", "אֲדָר", "הַשֵּׁינִי", "כּוֹתֵב", "תָּׄי״ו", "וְדַיּוֹ."]
def words : List String := paragraph1 ++ paragraph2

def firstAdar (throughEnd : Bool) : Nat := if throughEnd then 6 else 5
abbrev covered (months index : Nat) := index < months

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-unspecified» then decide ((context8s6p3.drop 0).take 2 = ["רִבִּי", "אָבִין"]) else
  if p = «rabbi-ila-jerusalem» then decide ((context8s6p3.drop 2).take 3 = ["בְּשֵׁם", "רִבִּי", "אִילָא."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context8s6p3.drop 70).take 8 = ["רִבִּי", "יוּדָה", "אוֹמֵר", "אֲדָר", "הַשֵּׁינִי", "כּוֹתֵב", "תָּׄי״ו", "וְדַיּוֹ."]) else
  false

theorem firstAdarEdges (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 7 = ["עַד", "רֹאשׁ", "אֲדָר", "עַד", "רֹאשׁ", "אֲדָר", "הָרִאשׁוֹן."] ∧
     (words.drop 18).take 7 = ["עַד", "סוֹף", "אֲדָר", "עַד", "סוֹף", "אֲדָר", "הָרִאשׁוֹן."]) ∧
    ((covered (firstAdar e) 5 ↔ e = true) ∧ ¬ covered (firstAdar e) 6) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem lastMonthInView (n : Nat) :
    (inPassage «rabbi-avin-unspecified» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (context8s6p3.drop 5).take 5 = ["וְהוּא", "שֶׁנָּדַר", "וְאַחַר", "כֵּן", "עִיבְּרוּ."] ∧
     (words.drop 32).take 4 = ["תִּשְׁרֵי", "רֹאשׁ", "הַשָּׁנָה", "לִנְדָרִים."] ∧
     (words.drop 38).take 9 = ["יַעֲלֶה", "רֹאשׁ", "חוֹדֶשׁ", "אֲדָר", "תַּחַת", "אֶלּוּל", "וִיהֵא", "מוּתָּר", "בְּאֶלּוּל."] ∧
     (words.drop 51).take 3 = ["אָסוּר", "בָּהּ", "וּבְעִיבּוּרָהּ."]) ∧
    (covered 13 n ∧ ¬covered 12 n ↔ n = 12) := by
  refine ⟨by decide, ?_⟩
  unfold covered
  omega

end Talmud.ElulAfterIntercalation
