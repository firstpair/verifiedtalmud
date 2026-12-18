import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ToothacheYears
open Catalog
set_option autoImplicit false

def residence (p : Person) (a b : Nat) := p=«jacob» ∧ (a+13+b=17)

def attribution7 : List String := ["רִבִּי", "הֲוָה", "יְתִיב", "לֵיהּ", "בְּצִיפּוֹרִין", "שִׁבְעָה", "עָשָׂר", "שְׁנִין.", "וְקָרָא", "עַל", "גַּרְמֵיהּ", "וַיְחִי", "יַעֲקֹב", "בְּאֶרֶץ", "מִצְרַיִם", "שְׁבַע", "עֶשְׂרֵה", "שָׁנָה.", "וַיְחִי", "יְהוּדָה", "בְצִיפּוֹרִין", "שְׁבַע", "עֶשְׂרֵה", "שְׁנִין.", "וּמִן", "גּוֹבֵּיהֶן", "עֲבַד", "תְּלַת", "עֶשְׂרֵה", "שְׁנִין", "חֲשֵׁישׁ", "שִׁינּוֹי.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן.", "כָּל", "אוֹתָן", "שְׁלֹשׁ", "עֶשְׂרֵה", "שָׁנָה", "לֹא", "מֵתָה", "חַיָּה", "בְּאֶרֶץ", "יִשְׂרָאֵל", "וְלֹא", "הִפִּילָה", "עוּבָּרָה", "בְּאֶרֶץ", "יִשְׂרָאֵל.", "וְלָמָּה", "חֲשֵׁישּׁ", "שִׁינּוֹי.", "חַד", "זְמָן", "הֲוָה", "עֲבַר.", "חָמָא", "חַד", "עֵיגַל", "מִיתְנְכֵיס.", "גָּעָה", "וְאָמְרָה", "לֵיהּ.", "רִבִּי.", "שֵׁיזְבִי.", "אֲמַר", "לֵיהּ.", "לְכָךְ", "נוֹצָרְתָּה.", "וּבְסוֹף", "הֵיךְ", "אִינְשִׁמָת.", "חָמְתוֹן", "אִין", "קְטָלוּן", "חָדָא", "קַן", "דְּעַכְבָּרִין.", "אֲמַר", "לוֹן.", "אַרְפּוּנוֹן.", "וְרַחֲמָיו", "עַל", "כָּל", "מַעֲשָׂיו", "כְּתִיב."]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution7.drop 0).take 3 = ["רִבִּי", "הֲוָה", "יְתִיב"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution7.drop 33).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן."]) else
  false

theorem overlap (a b c d : Nat) (x : residence «jacob» a b) (y : residence «jacob» c d) : (participant «rabi» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (max a c +9≤min (a+13) (c+13)) := by
  refine ⟨by decide, ?_⟩
  unfold residence at *
  grind

theorem sharp (a b : Nat) (x : residence «jacob» a b) : (participant «rabi» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((13-a=9 ↔ b=0) ∧ (a=0 ↔ 13-b=9)) := by
  refine ⟨by decide, ?_⟩
  unfold residence at *
  grind

end Talmud.ToothacheYears
