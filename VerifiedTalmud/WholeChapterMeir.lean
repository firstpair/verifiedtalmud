import VerifiedTalmud.Catalog
/-! 9:3:6. The flag marks the one excepted ruling, about a changed name or town. The explicit statement is needed because one ruling is excepted. -/
namespace Talmud.WholeChapterMeir
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בַּר", "הַמְנוּנָא", "רַב", "אָדָא", "בַּר", "אָחָא", "בְשֵׁם", "רַב.", "דְּרִבִּי", "מֵאִיר", "הִיא.", "מֶה", "חָמִית", "מֵימַר", "כֵּן.", "אָמַר", "רִבִּי", "מָנָא.", "בְּגִין", "דְּאָמַר", "רַב", "הוּנָא", "בְשֵׁם", "רַב.", "כָּל", "הָהֵין", "פִּרְקָא", "דְּרִבִּי", "מֵאִיר", "חוּץ", "מִשִּׁינָּה", "שְׁמוֹ", "וּשְׁמָהּ", "שֵׁם", "עִירוֹ", "וְשֵׁם", "עִירָהּ.", "דְּלָא", "תִסְבּוֹר", "מֵימַר.", "קַיְימֵיהּ", "דְּרִבִּי", "מֵאִיר", "הִיא", "תַנְנָיֵיהּ", "דְּרַבָּנִן.", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר.", "דְּרִבִּי", "מֵאִיר", "הִיא.", "אָמַר", "רִבִּי", "יוֹסֵי.", "בְּגִין", "דְּרַב", "וּשְׁמוּאֵל", "תְּרֵיהוֹן", "אָמְרִין.", "הֲלָכָא", "כְּרִבִּי", "לָעְזָר.", "דְּלָא", "תִסְבּוֹר", "מֵימַר", "אוֹף", "הָכָא.", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר.", "דְּרִבִּי", "מֵאִיר", "הִיא."]

abbrev meirs (nameChanged : Bool) := !nameChanged

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-hamnuna» then decide ((words.drop 1).take 3 = ["בָּא", "בַּר", "הַמְנוּנָא"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["מֵאִיר"]) else
  if p = «rav-huna» then decide ((words.drop 23).take 1 = ["הוּנָא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 60).take 1 = ["וּשְׁמוּאֵל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-abba-b-hamnuna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 13 = ["כָּל", "הָהֵין", "פִּרְקָא", "דְּרִבִּי", "מֵאִיר", "חוּץ", "מִשִּׁינָּה", "שְׁמוֹ", "וּשְׁמָהּ", "שֵׁם", "עִירוֹ", "וְשֵׁם", "עִירָהּ."]) ∧
    (meirs c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rebbi-abba-b-hamnuna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 48).take 7 = ["לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר.", "דְּרִבִּי", "מֵאִיר", "הִיא."]) ∧
    (meirs true ≠ meirs false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WholeChapterMeir
