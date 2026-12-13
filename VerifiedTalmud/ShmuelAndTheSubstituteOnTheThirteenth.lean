import VerifiedTalmud.Catalog
/-! 9:6:7. Compare the two replies about the thirteenth. Removing the single negative from the second leaves the same three Hebrew words as the first, in the same order. Measure from each teacher’s opening title to the start of the verdict. The introduction of Rabbi Shmuel bar Rav Yitzḥak is three words longer, independently of the added word of negation. -/
namespace Talmud.ShmuelAndTheSubstituteOnTheThirteenth
open Catalog

def words : List String := ["וּתְמוּרַת", "חַטָּאת", "דְּאִיתְפַּלְּגוֹן.", "הֵמִיר", "בּוֹ", "בִּשְׁלֹשָׁה", "עָשָׂר.", "רִבִּי", "זְעוּרָה", "אָמַר.", "תְּמוּרָתוֹ", "קְרֵיבָה", "שְׁלָמִים.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצחָק", "אָמַר.", "אֵין", "תְּמוּרָתוֹ", "קְרֵיבָה", "שְׁלָמִים."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def positions := [10, 19]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 13).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצחָק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 3).take 4 = ["הֵמִיר", "בּוֹ", "בִּשְׁלֹשָׁה", "עָשָׂר."] ∧
     (words.drop 10).take 3 = ["תְּמוּרָתוֹ", "קְרֵיבָה", "שְׁלָמִים."] ∧
     (words.drop 19).take 4 = ["אֵין", "תְּמוּרָתוֹ", "קְרֵיבָה", "שְׁלָמִים."]) ∧
    (let a := 10; let b := 19; ((words.drop a).take 3).map letters = (words.drop (b+1)).map letters ∧ b+4 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 7).take 3 = ["רִבִּי", "זְעוּרָה", "אָמַר."] ∧
     (words.drop 13).take 6 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצחָק", "אָמַר."] ∧
     (words.drop 19).take 4 = ["אֵין", "תְּמוּרָתוֹ", "קְרֵיבָה", "שְׁלָמִים."]) ∧
    (positions = [7+3,13+6]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelAndTheSubstituteOnTheThirteenth
