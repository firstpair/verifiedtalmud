import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:4. For the question Rabbi Yona reports from Rav Hoshaya, number the starting generation as the first. Exactly two generational steps lead to the first index meeting the third-generation threshold. With the same third-generation rule on both sides of the reported comparison, all indexed answers agree exactly when both starting generations agree. This models the comparison without assuming its linguistic argument proves identity. -/
namespace Talmud.YonaOnTheThreeGenerations
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "אָמַר.", "רַב", "הוֹשַׁעְיָה", "בָעֵי.", "גֵּרִים", "הַבָּאִים", "מִלּוּבִּי", "מָהוּ", "לְהַמְתִּין", "לָהֶן", "שְׁלֹשָׁה", "דוֹרוֹת.", "אָמַר", "רִבִּי", "יוֹנָה", "בֶּן", "צְרוּיָה.", "מִן", "מָה", "דַנָן", "חֲמֵיי", "הַהֵן", "פוּלָא", "מִיצְרִיָיא", "כְדוֹן", "רְטִיב", "אִינּוּן", "צְוָוחִין", "לֵיהּ", "לוּבִּי.", "כְּדוּ", "נְגִיב", "אִינּוּן", "צְוָוחִין", "לֵיהּ", "פּוּל", "מִצְרִיי.", "הָדָא", "אָמְרָה.", "גֵּר", "מִלּוּבִּי", "צָרִיךְ", "לְהַמְתִּין", "ג׳", "דוֹרוֹת.", "הָדָא", "אָמְרָה.", "הוּא", "לוּבִּי", "הוּא", "מִצְרִי.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "אוֹשַׁעְיָה", "הֲלָכָה", "כְדִבְרֵי", "הַתַּלְמִיד.", "דִּבְרֵי", "חֲכָמִים.", "כָּל", "מִין", "פִּרְדּוֹת", "אֶחָד."]

def reached (first current : Nat) := first + 2 ≤ current

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav-hoshaya» then decide ((words.drop 3).take 2 = ["רַב", "הוֹשַׁעְיָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-jonah-from-bostra» then decide ((words.drop 15).take 4 = ["רִבִּי", "יוֹנָה", "בֶּן", "צְרוּיָה."]) else
  if p = «rabbi-yitzhak-b-nahman» then decide ((words.drop 53).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 58).take 2 = ["רִבִּי", "אוֹשַׁעְיָה"]) else
  false

theorem textualCase (first n : Nat) :
    (participant «rebbi-jonah-from-bostra» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 6).take 8 = ["גֵּרִים", "הַבָּאִים", "מִלּוּבִּי", "מָהוּ", "לְהַמְתִּין", "לָהֶן", "שְׁלֹשָׁה", "דוֹרוֹת."] ∧
     (words.drop 41).take 6 = ["גֵּר", "מִלּוּבִּי", "צָרִיךְ", "לְהַמְתִּין", "ג׳", "דוֹרוֹת."]) ∧
    ((¬ reached first n ∧ reached first (n+1)) ↔ n = first + 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold reached
  omega

theorem consequence (a b : Nat) :
    (participant «rebbi-jonah-from-bostra» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 47).take 6 = ["הָדָא", "אָמְרָה.", "הוּא", "לוּבִּי", "הוּא", "מִצְרִי."]) ∧
    ((∀ n, reached a n ↔ reached b n) ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold reached
  constructor
  · intro h
    have x := h (a+2)
    have y := h (b+2)
    omega
  · rintro rfl n
    rfl

end Talmud.YonaOnTheThreeGenerations
