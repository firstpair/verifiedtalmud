import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FastingMeasures
open Catalog
set_option autoImplicit false

def difference (p : Person) (o z d : Nat) := p=«rabbi-shimon-b-lakish» ∧ (o≤z ∧ z<d)

def attribution11 : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בָּעֵי.", "מָה", "הֲוָה", "לֵיהּ", "לְמֵימַר", "בֵּיהּ.", "לֹא", "תְעוּנֶּה.", "אֶלָּא", "לֹא", "תֹאכַל.", "כָּל", "אֲכִילוֹת", "שֶׁבַּתּוֹרָה", "כְּזַיִת.", "וְכָאן", "כְּכוֹתֶבֶת.", "אָמַר", "רַב", "הוֹשַׁעְיָה.", "הִשָּׁמֵר", "פֶּן", "וְלֹא", "תְעוּנֶּה.", "הַא", "תְלַת", "אַזְהָרָן.", "אָמַר", "רִבִּי", "חוּנָה.", "הִשָּׁמֵר", "בְּאוֹתָהּ", "הָאֲמִירָה", "שֶׁאָמַרְתִּי", "לָךְ.", "הִשָּׁמֶר", "בְּנֶגַע", "הַצָּרַעַת", "לִשְׁמוֹר", "מְאֹד", "וְלַעַשׂוֹת", "וגו׳.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "[לֹא]", "יֵאָמֵר", "עוֹנֶשׁ", "בִּמְלָאכָה", "שֶׁאֵינוֹ", "צָרִיךְ.", "הָיִיתִי", "לָמֵד", "מִן", "הָעִינּוּי.", "[מַה", "אִם", "הָעִינּוּי]", "הַקַּל", "חַיָיבִין", "כָּרֵת.", "מְלָאכָה", "הַחֲמוּרָה", "אֶינוֹ", "דִין", "שֶׁיְּהוּ", "חַיָיבִין", "עָלֶיהָ", "כָרֵת.", "הָא", "לֹא", "נֶאֲמַר", "עוֹנֶשׁ", "בִּמְלָאכָה", "אֶלָּא", "לִיתֵּן", "אַזְהָרָה", "לְפָנָיו.", "מָה", "עוֹנֶשׁ", "שֶׁנֶּאֱמַר", "בִּמְלָאכָה", "אַזְהָרָה", "לְפָנָיו.", "אַף", "עוֹנֶשׁ", "שֶׁנֶּאֱמַר", "בְּעִינּוּי", "אַזְהָרָה", "לְפָנָיו.", "אָמַר", "רִבִּי", "זְעוּרָה.", "הָדָא", "אָמְרָה.", "לְמֵידִין", "גְּזֵירָה", "שָׁוָה", "אֲפִילוּ", "מוּפְנֶה", "מִצַּד", "אֶחָד.", "אָמַר", "רִבִּי", "יוּדָן.", "וְלֹא", "דְרִבִּי", "עֲקִיבָה", "הִיא.", "דְּרִבִּי", "עֲקִיבָה", "אָמַר.", "לְמֵידִין", "מִגְּזֵירָה", "שָׁוָה", "אַף", "עַל", "פִּי", "שֶׂאֵינָהּ", "מוּפְנָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution11.drop 22).take 2 = ["רַב", "הוֹשַׁעְיָה."]) else
  if p = «rebbi-huna» then decide ((attribution11.drop 32).take 2 = ["רִבִּי", "חוּנָה."]) else
  if p = «rabbi-chiyya» then decide ((attribution11.drop 47).take 2 = ["רִבִּי", "חִיָיה."]) else
  if p = «rav-zera» then decide ((attribution11.drop 95).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  if p = «rabbi-yudan» then decide ((attribution11.drop 107).take 2 = ["רִבִּי", "יוּדָן."]) else
  if p = «rabbi-akiva» then decide ((attribution11.drop 110).take 3 = ["דְרִבִּי", "עֲקִיבָה", "הִיא."]) else
  false

theorem witness (o d : Nat) : (participant «rabbi-oshaya» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rabbi-akiva» = true) ∧
    (difference «rabbi-shimon-b-lakish» o o d ↔ o<d) := by
  refine ⟨by decide, ?_⟩
  unfold difference at *
  grind

theorem increase (o z d k : Nat) (x : difference «rabbi-shimon-b-lakish» o z d) : (participant «rabbi-oshaya» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rabbi-akiva» = true) ∧
    (¬difference «rabbi-shimon-b-lakish» o (z+k) d ↔ d-z≤k) := by
  refine ⟨by decide, ?_⟩
  unfold difference at *
  grind

end Talmud.FastingMeasures
