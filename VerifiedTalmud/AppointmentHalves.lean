import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AppointmentHalves
open Catalog
set_option autoImplicit false

def divided (p : Person) (a b : Nat) := p=«rebbi-mattaniah» ∧ (a<2 ∧ b<2)

def attribution3 : List String := ["אָמַר", "רִבִּי", "מַתַּנְיָה.", "לְעוֹלָם", "אֵין", "הַגְּדוּלָּה", "מְכַפֶּרֶת", "עַד", "שֶׁתִּיוָודַע", "לוֹ", "גְדוּלָּתוֹ.", "אָכַל", "חֲצִי", "זַיִת", "עַד", "שֶׁלֹּא", "נִתְמַנֶּה", "וַחֲצִי", "זַיִת", "מִשֶׁנִּתְמַנֶּה.", "אֲפִילוּ", "בֶעֱלֵם", "אֶחָד", "פָּטוּר.", "סָפֵק", "חֲצִי", "זַיִת", "עַד", "שֶׁלֹּא", "נְתְמַנֶּה", "וְסָפֵק", "חֲצִי", "זַיִת", "מִשֶׁנִּתְמַנֶּה.", "מֵבִיא", "אָשָׁם", "תָּלוּי.", "מָצִינוּ", "דָבָר", "עִיקָּרוֹ", "פָטוּר", "סְפֵיקוֹ", "חַיָיב.", "וְלֹא", "אַשְׁכַּחְנָן", "כֵּן.", "אָכַל", "שְׁנֵי", "זֵיתִים", "וְנִתְוַודַּע", "לָךְ", "בְּוַודַּייוֹ", "שֶׁלְּאֶחָד", "מֵהֶן.", "שֵׁינִי", "עָמַד", "לוֹ", "בִסְפֵיקוֹ.", "רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָיא", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "מַה", "נַפְשָׁךְ.", "חֵלֶב", "אָכַל", "כִּיפֵּר.", "אָמַר", "רִבִּי", "יוֹסֵי.", "כָּל", "דָּבָר", "שֶׁנִּרְאֶה", "עָלָיו", "לְהָבִיא", "אָשָׁם", "תָּלוּי", "יְדִיעַת", "סְפֵיקָהּ", "קוֹבְעַתּוּ", "לְחַטָּאוֹ.", "הֲרֵי", "מָצִינוּ", "דָבָר", "עִיקָּרוֹ", "פָטוּר", "וּסְפֵיקוֹ", "חַיָיב.", "וָכָא", "עִיקָּרוֹ", "פָטוּר", "וּסְפֵיקוֹ", "חַיָיב."]

def participant (p : Person) : Bool :=
  if p = «rebbi-jacob-the-southerner» then decide ((attribution3.drop 58).take 3 = ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָיא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 62).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  false

theorem exception (a b : Nat) (h : divided «rebbi-mattaniah» a b) (y : 2≤a+b) : (participant «rebbi-jacob-the-southerner» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (a=1 ∧ b=1) := by
  refine ⟨by decide, ?_⟩
  unfold divided at *
  grind

theorem contrast (a b : Nat) (h : a+b=2) : (participant «rebbi-jacob-the-southerner» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((¬divided «rebbi-mattaniah» a b ↔ a=0 ∨ b=0) ∧ (a=b ↔ divided «rebbi-mattaniah» a b)) := by
  refine ⟨by decide, ?_⟩
  unfold divided at *
  grind

end Talmud.AppointmentHalves
