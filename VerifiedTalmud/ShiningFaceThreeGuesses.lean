import VerifiedTalmud.Catalog
/-! 3:2:6–7. Count wine, usury and pig raising. The sage denies all three and gives learning as the cause. Rabbi Abbahu’s face shone for a newly found old teaching. -/
namespace Talmud.ShiningFaceThreeGuesses
open Catalog

def paragraph6 : List String := ["חַמִיתֵּיהּ", "חָדָא", "מַטְרוֹנִיתָא", "אַפּוֹי", "נְהוֹרִין.", "אָמְרָה.", "סַבָּא", "סַבָּא.", "חָדָא", "מֵהֲנֵי", "תְלַת", "מִלָּה", "אִית", "בָּךְ.", "אוֹ", "דִּשְׁתוּיֵי", "חֲמְרָא", "אַתְּ", "אוֹ", "דְמַלְוֵי", "בְרִבִּית", "אַתְּ", "אוֹ", "דִמְגַדֵּל", "חֲזִרֵי", "אַתְּ.", "אֲמַר", "לָהּ.", "תִּיפַּח", "רוּחָא", "דְּהַהִיא", "אִיתָּתָא.", "דְּחָדָא", "מֵהָלֵין", "תְּלַת", "מִלַּיָיא", "לֵית", "בָּן.", "אֶלָּא", "אוּלְפָּן", "דִּשְׁכִיחָא", "לֵיהּ.", "דְּהָכֵין", "כְּתִיב", "חָכְמַת", "אָדָם", "תָּאִיר", "פָּנָיו."]
def paragraph7 : List String := ["רִבִּי", "אַבָּהוּ", "אֲתִי", "לְטִבֵּירְיָּא.", "חְמוֹנֵַאי", "תַּלְמִידֹי", "דְרִבִּי", "יוֹחָנָן", "אַפּוֹי", "נְהִירִין.", "אָמְרוּן", "תַּלְמִודֹיי", "לְרִבִּי", "יוֹחָנָן.", "אַשְׁכַּח", "רִבִּי", "אַבָּהוּ", "סִימוֹן.", "אֲתָא", "לְגַבֵּיהּ.", "אֲמַר", "לֵיהּ.", "מַאי", "חַדְּתָא", "שְׁמַעְתָּ.", "אֲמַר", "לֵיהּ.", "תוֹסֶפְתָּא", "עַתִּיקָא.", "קְרָא", "עֲלֵיהּ.", "חָכְמַת", "אָדָם", "תָּאִיר", "פָּנָיו."]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 48).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 55).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (w u p : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["חָדָא", "מֵהֲנֵי", "תְלַת", "מִלָּה", "אִית", "בָּךְ."]) ∧
    (w = 1 → u = 1 → p = 1 → w + u + p = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 75).take 2 = ["תוֹסֶפְתָּא", "עַתִּיקָא."] ∧
     (words.drop 44).take 4 = ["חָכְמַת", "אָדָם", "תָּאִיר", "פָּנָיו."]) ∧
    (k = 3 → k - 3 = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShiningFaceThreeGuesses
