import VerifiedTalmud.Catalog
/-! 2:7:6. Rabbi Ammi measures the interval for the vessels from the same time of day. In uniform hours, the full interval requires at least seventy-two elapsed hours. Starting later in a day and ending earlier on the third following date falls short, even though the dates are three days apart. -/
namespace Talmud.FullDaysForKutahVessels
open Catalog

def words : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "הָיָה", "לֹו", "יַיִן", "קוֹסֵס.", "יְהַב", "בְּגַוֵּיהּ", "שְׂעָרִין", "בְּגִין", "דְּיִתְמַע.", "שְׁאַל", "לְרִבִּי", "אִימִּי.", "אֲמַר", "לֵיהּ.", "צְרִיךְ", "אַתְּ", "לְבָעֵר.", "[רִבִּי", "חֲנִינָה", "בְּרֵיהּ", "דְּרִבִּי", "כִּהַיי", "הֲוָה", "לֵיהּ", "דְּבַשׁ", "מְזוּיָיף", "בְּסוֹלֶת.", "שָׁאַל", "לְרִבִּי", "מָנָא.", "אָמַר", "לֵיהּ.", "צָרִיךְ", "אַתְּ", "לְבָעֵר.]", "חַד", "מִן", "אילֵּין", "דְּרִבִּי", "כִירַיי", "הֲוָה", "לֵיהּ", "גָּרְבִין", "דִּמְשַׁח", "בְּגַו", "אוֹצְרֵהּ", "דְחִיטַּיָּא", "שְׁאַל", "לְרַבָּנִין.", "אָמְרִין", "לֵיהּ.", "אֵיזִיל", "גְּרוֹף", "מִן", "תּוֹחְתֵּיהֶן.", "הוֹרֵי", "רִבִּי", "אִימִּי", "בְאִילֵּין", "גַּרְבָּיַיא", "דְּכוּתָחָא.", "מְמַלֵּא", "אוֹתָן", "מַיִם", "שְׁלֹשָׁה", "יָמִים", "מֵעֵת", "לָעֵת."]

def elapsed (start finish : Nat) := start + 3*24 ≤ finish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 61).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 60).take 6 = ["הוֹרֵי", "רִבִּי", "אִימִּי", "בְאִילֵּין", "גַּרְבָּיַיא", "דְּכוּתָחָא."] ∧
     (words.drop 66).take 7 = ["מְמַלֵּא", "אוֹתָן", "מַיִם", "שְׁלֹשָׁה", "יָמִים", "מֵעֵת", "לָעֵת."]) ∧
    (elapsed a b ↔ a ≤ b ∧ 72 ≤ b-a) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

theorem consequence (s t : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 69).take 4 = ["שְׁלֹשָׁה", "יָמִים", "מֵעֵת", "לָעֵת."]) ∧
    (s < 24 → t < s → ¬ elapsed s (3*24+t)) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

end Talmud.FullDaysForKutahVessels
