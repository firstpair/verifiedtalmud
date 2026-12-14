import VerifiedTalmud.Catalog
/-! 17:7:3. The first flag selects Rebbi Yose’s view, the second a handle. The view itself is taken from the Mishnah (Shabbat 17:8): covers of vessels are moved with or without a handle. Rav’s ruling, reported by Abba bar Cahana and Rav Ḥiyya bar Ashi, follows it. Abba bar Cahana is the catalog’s rebbi-abba-b-kahana. The flags are as before; without Rebbi Yose’s view the cover needs a handle. -/
namespace Talmud.CoversFollowRebbiYose
open Catalog

def words : List String := ["כָּל", "כִּסּוּיֵי", "הַכֵּלִים", "וכו׳.", "אַבָּא", "בַּר", "כַּהֲנָא", "רַב", "חִיָיה", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְּרִבִּי", "יוֹסֵי."]

abbrev movable (yoseView hasHandle : Bool) := hasHandle || yoseView

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 4).take 3 = ["אַבָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 7).take 4 = ["רַב", "חִיָיה", "בַּר", "אַשִּׁי"]) else
  if p = «rav» then decide ((words.drop 11).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 3 = ["הֲלָכָה", "כְּרִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 3 = ["הֲלָכָה", "כְּרִבִּי", "יוֹסֵי."]) ∧
    (movable true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["כָּל", "כִּסּוּיֵי", "הַכֵּלִים"]) ∧
    (movable false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CoversFollowRebbiYose
