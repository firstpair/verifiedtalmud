import VerifiedTalmud.Catalog
/-! 1:3:4. Record the reactions of the two sages before whom he said it. Rabbi Yirmeya rebuked him and cited a Mishnah against the inference. -/
namespace Talmud.HaggaiDistantRedemption
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חַגַּיי", "מַתְנִיתָא", "אָמְרָה", "כֵן", "שֶׁאֵין", "מְחַלְלִין", "מָעוֹת", "עַל", "הַפֵּירוֹת", "בְּרִיחוּק", "מָקוֹם.", "אָמְרָהּ", "קוֹמֵיהּ", "רִבִּי", "אֲבִינָא", "וְקַלְּסֵיהּ.", "אָמְרָהּ", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "וְקַנְתְּרֵיהּ.", "וְהָתַנִּינָן", "מָעוֹת", "בִּירוּשָׁלֵם", "וּפֵירוֹת", "בִּמְדִינָה.", "שַׁנְיָיא", "הִיא", "שֶׁהָיָה", "בְּמָקוֹם", "אֶחָד.", "כַּד", "נְפַק", "רִבִּי", "חַגַּיי", "אַשְׁכַּח", "תַּנֵּי", "מָעוֹת", "וּפֵירוֹת", "בִּירוּשָׁלֵם", "מָעוֹת", "וּפֵירוֹת", "בִּמְדִינָה.", "אָמַר", "אִין", "הֲוָה", "שְׁמִיעַ", "רִבִּי", "יִרְמְיָה", "הָדָא", "מִילְתָא", "יְאוּת", "קַנְטְרִי.", "בָּעֵא", "מַחֲזִיר", "בֵּיהּ.", "אָמַר", "לֵיהּ", "רִבִּי", "זְעִירָא", "לֹא", "תַחְזוֹר", "בָּךְ.", "דְּאָמַר", "רִבִּי", "לָעְזָר", "דְּרִבִּי", "מֵאִיר", "וְרַבָּנִין", "בִּדְמַאי", "הָא", "בְּוַדַּאי", "לֹא.", "מִן", "דְּאָמַר", "רִבִּי", "לָעְזָר", "דְּרִבִּי", "מֵאִיר", "הִיא", "הָדָא", "אָמְרָה", "הוּא", "דְמַאי", "הוּא", "וַדַּאי."]

abbrev praised (p : Person) : Bool := decide (p = «rabbi-avina»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 2).take 1 = ["חַגַּיי"]) else
  if p = «rabbi-avina» then decide ((words.drop 16).take 1 = ["אֲבִינָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 21).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 13).take 5 = ["אָמְרָהּ", "קוֹמֵיהּ", "רִבִּי", "אֲבִינָא", "וְקַלְּסֵיהּ."]) ∧
    (praised «rabbi-avina» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 18).take 5 = ["אָמְרָהּ", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "וְקַנְתְּרֵיהּ."]) ∧
    (praised «rabbi-yirmeyah» = false ∧ praised «rabbi-avina» ≠ praised «rabbi-yirmeyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaggaiDistantRedemption
