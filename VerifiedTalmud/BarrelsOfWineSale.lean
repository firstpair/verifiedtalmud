import VerifiedTalmud.Catalog
/-! 6:1:5–6. A true flag means the buyer said to pile the goods so that he would acquire them. The rule cited by Rabbi Bun bar Ḥiyya is limited to that case. Index the wordings 0, 1 and 2 in order. Level 2 is good wine by the standard of the place, level 1 by the standard of the shop and level 0 means even vinegar is accepted. -/
namespace Talmud.BarrelsOfWineSale
open Catalog

def paragraph5 : List String := ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "הַבּוֹרֵר", "צְרוֹרוֹת", "מִתּוֹךְ", "כֵּירִייוֹ", "שֶּׁלַּחֲבֵירוֹ", "חַיָיב", "לִשְׁפוֹת", "לוֹ.", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא", "אָמַר.", "בָּאוֹמֵר.", "צְבוֹר", "וְאֶקְנֶה.", "אֲבָל", "אִם", "הָיוּ", "צְבוּרִין", "מִשָּׁעָה", "רִאשׁוֹנָה", "לֹא", "בְדָא."]
def paragraph6 : List String := ["תַּנֵּי.", "מֵאָה", "חָבִיּוֹת", "אֲנִי", "מוֹכֵר", "לָךְ.", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "יַיִן", "יָפֶה", "כְּרוֹב", "הַיַּיִן", "הַנִּמְכָּר", "בְּאוֹתוֹ", "מָקוֹם.", "מֵאָה", "חָבִיּוֹת", "יַיַן", "אֲנִי", "מוֹכֵר", "לָךְ.", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "יַיִן", "יָפֶה", "כְּרוֹב", "הַיַּיִן", "הַנִּמְכָּר", "בְּאוֹתוֹ", "חָנוּת.", "מֵאָה", "חָבִיּוֹת", "אֵילּוּ", "אֲנִי", "מוֹכֵר", "לָךְ.", "אֲפִילי", "חוֹמֵץ", "הִגִּיעוּ.", "רִבִּי", "חִיָיה", "בַּר", "וָוה.", "בְּשֶּׁהָיוּ", "הַקַּנְקַנִּים", "לְלוֹקֵחַ", "יְכִיל", "מֵימַר", "לֵיהּ.", "לִשְּׁתִּיָיה", "מָכַרְתִּיו", "לָךְ."]

def words : List String := paragraph5 ++ paragraph6
abbrev quality (n : Nat) : Nat := if n = 0 then 2 else if n = 1 then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 2).take 3 = ["בּוּן", "בַּר", "חִיָיה."]) else
  if p = «rebbi-bibon-b-cahana» then decide ((words.drop 16).take 3 = ["בּוּן", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 73).take 3 = ["חִיָיה", "בַּר", "וָוה."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-bibon-b-cahana» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 21).take 10 = ["צְבוֹר", "וְאֶקְנֶה.", "אֲבָל", "אִם", "הָיוּ", "צְבוּרִין", "מִשָּׁעָה", "רִאשׁוֹנָה", "לֹא", "בְדָא."]) ∧
    ((a && true) = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-bibon-b-cahana» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 32).take 5 = ["מֵאָה", "חָבִיּוֹת", "אֲנִי", "מוֹכֵר", "לָךְ."] ∧
     (words.drop 47).take 6 = ["מֵאָה", "חָבִיּוֹת", "יַיַן", "אֲנִי", "מוֹכֵר", "לָךְ."] ∧
     (words.drop 63).take 6 = ["מֵאָה", "חָבִיּוֹת", "אֵילּוּ", "אֲנִי", "מוֹכֵר", "לָךְ."]) ∧
    (quality 0 = 2 ∧ quality 1 = 1 ∧ quality 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelsOfWineSale
