import VerifiedTalmud.Catalog
/-! 1:7:18. Use zero for no participation, one for joining others, two for independent participation and three for no report. The second Passover alone strictly orders all three stated positions. Among the three rulings, only Rabbi Meir combines independent participation in the first offering with joining others for the second. -/
namespace Talmud.ThreePositionsOnWomensPassover
open Catalog

def words : List String := ["וְאַתְיָיא", "כְּמָאן", "דְּאָמַר", "פִּסְחָן", "שֶׁלְּנָשִׁים", "רְשׁוּת.", "תַּנֵּי.", "הָאִשָּׁה", "עוֹשָׂה", "פֶסַח", "הָרִאשוֹן", "לְעַצְמָהּ", "וְהַשֵּׁינִי", "טְפֵילָה", "לָאֲחֵרִים.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "הָאִשָּׁה", "עוֹשָׂה", "פֶסַח", "שֵׁינִי", "לְעַצְמָהּ", "אֵין", "צָרִיךְ", "לוֹמַר", "הָרִאשׁוֹן.", "רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "הָאִשָּׁה", "עוֹשָׂה", "פֶסַח", "רִאשׁוֹן", "טְפֵילָה", "לָאֲחֵרִים", "וְאֵינָהּ", "עוֹשָׂה", "פֶּסַח", "שֵׁינִי.", "מַה", "טַעֲמָא", "דְּרִבִּי", "מֵאִיר.", "אִישׁ", "שֶׂה", "לְבֵית", "אָבוֹת.", "וְאִם", "רָצוּ", "לַבָּיִת.", "מַה", "טַעֲמָה", "דְּרִבִּי", "יוֹסֵי.", "אִישׁ", "שֶׂה", "לְבֵית", "אָבוֹת.", "כָּל", "שֶׁכֵּן", "לַבָּיִת.", "מַה", "טַעֲמָה", "דְּרִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אִישׁ", "לֹא", "אִשָּׁה.", "מַה", "מְקַיְימִין", "רַבָּנִן", "אִישׁ.", "פְּרָט", "לְקָטָן.", "אָמַר", "רִבִּי", "יוֹנָה.", "אֲפִילוּ", "כְּמָאן", "דָּמַר", "חוֹבָה", "שַׁנְיָיא", "הִיא", "שֶׁהַדָּבָר", "מְסוּיָים.", "שֶׁלּא", "יִקָּבַע", "הַדָּבָר", "חוֹבָה."]

def standing (p : Person) (second : Bool) : Nat := if p = «rabbi-yose-b-chalafta» then 2 else if p = «rabbi-meir» then (if second then 1 else 2) else if p = «rabbi-elazar-b-shimon» then (if second then 0 else 1) else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 30).take 4 = ["רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 7).take 8 = ["הָאִשָּׁה", "עוֹשָׂה", "פֶסַח", "הָרִאשוֹן", "לְעַצְמָהּ", "וְהַשֵּׁינִי", "טְפֵילָה", "לָאֲחֵרִים."] ∧
     (words.drop 21).take 5 = ["הָאִשָּׁה", "עוֹשָׂה", "פֶסַח", "שֵׁינִי", "לְעַצְמָהּ"] ∧
     (words.drop 41).take 4 = ["וְאֵינָהּ", "עוֹשָׂה", "פֶּסַח", "שֵׁינִי."]) ∧
    ((standing «rabbi-elazar-b-shimon» b < standing «rabbi-meir» b ∧ standing «rabbi-meir» b < standing «rabbi-yose-b-chalafta» b) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 9).take 6 = ["פֶסַח", "הָרִאשוֹן", "לְעַצְמָהּ", "וְהַשֵּׁינִי", "טְפֵילָה", "לָאֲחֵרִים."] ∧
     (words.drop 37).take 4 = ["פֶסַח", "רִאשׁוֹן", "טְפֵילָה", "לָאֲחֵרִים"]) ∧
    ((standing p false = 2 ∧ standing p true = 1) ↔ p = «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rabbi-meir»
  · subst p
    decide
  · by_cases y : p = «rabbi-yose-b-chalafta»
    · subst p
      decide
    · simp [standing,h,y]
      split <;> decide

end Talmud.ThreePositionsOnWomensPassover
