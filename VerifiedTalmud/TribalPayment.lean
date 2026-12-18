import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TribalPayment
open Catalog
set_option autoImplicit false

def recipient (p : Person) (a t n : Nat) := (p=«rabbi-yochanan-b-napacha» ∧ t=a ∧ n=0) ∨ (p=«rabbi-shimon-b-lakish» ∧ n=a ∧ t=0)

def attribution10 : List String := ["מָחַל", "וְאַחַר", "כָּךְ", "אָכַל", "תַּפְלוּגְתָא", "דְּרִבִּי", "יוֹחָנָן", "וּדְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "דְּאִיתְפַּלְּגוּן", "גָּזַל", "תְּרוּמָה", "מִשֶּׁל", "אֲבִי", "אִמּוֹ", "כֹּהֵן", "רִבִּי", "יוֹחָנָן", "אָמַר", "מְשַׁלֵּם", "לְשֵׁבֶט.", "וְרֵישׁ", "לָקִישׁ", "אָמַר", "מְשַׁלֵּם", "לְעַצְמוֹ.", "אָמַר", "רִבִּי", "יוֹנָה", "כָּךְ", "הָיָה", "מֵשִׁיב", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לְרִבִּי", "יוֹחָנָן", "עַל", "דַּעֲתָּךְ", "דְּתֵימַר", "מְשַׁלֵּם", "לְשֵׁבֶט.", "וְהָא", "תַנִּינָן", "גָּנַב", "תְּרוּמַת", "הֶקְדֵּשׁ", "וַאֲכָלָהּ", "מְשַׁלֵּם", "שְׁנֵי", "חוֹמְשִׁין", "וְקֶרֶן.", "וִישַׁלֵּם", "שְׁלֹשָׁה.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַתּוֹרָה", "אָמְרָה", "יָצָא", "בוֹ", "יְדֵי", "גְזֵילָה.", "אָמַר", "לֵיהּ", "רִבִּי", "זְעִירָא", "לְרִבִּי", "אִיסִי", "תַּרְתֵּין", "מִילִין", "אָמְרִין", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "וְלֵית", "אַתּוּן", "אָמְרִין", "מֵהֶן", "אָמַר", "רִבִּי", "יוֹחָנָן", "יָצָא", "יְדֵי", "גְזֵילוֹ", "וְלֵית", "אַתּוּן", "אָמְרִין", "מָהוּ", "כְדוֹן", "וְנָתַן", "לַכֹּהֵן", "אֶת", "הַקּוֹדֶשׁ.", "מִכֵּיוָן", "שֶׁנְּתָנוֹ", "לוֹ", "יָצָא", "יְדֵי", "גְזֵילוֹ.", "אַתּוּן", "אָמְרִין", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "בְּמָקוֹם", "שְׁחִיטָתָהּ", "שָׁם", "תְּהֵא", "שְׂרֵיפָתָהּ.", "וְלֵית", "אַתּוּן", "מֵינהֶון.", "מָהוּ", "כְדוֹן.", "רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה", "עַל", "פִּרְשָׁהּ", "יִשְׂרוֹף.", "מַה", "אַתְּ", "שְׁמַע", "מִינָהּ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אִימִּי", "מְקוֹם", "פְּרִישָׁתָהּ", "מֵחַיִים", "שָׁם", "תְהֵא", "שְׂרֵיפָתָהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution10.drop 29).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-assi» then decide ((attribution10.drop 57).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rav-zera» then decide ((attribution10.drop 70).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution10.drop 120).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-oshaya» then decide ((attribution10.drop 123).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution10.drop 132).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-ammi» then decide ((attribution10.drop 135).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem conserved (a t n : Nat) (x : recipient «rabbi-yochanan-b-napacha» a t n ∨ recipient «rabbi-shimon-b-lakish» a t n) : (participant «rabbi-yonah» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-ammi» = true) ∧
    (t+n=a ∧ (t=0 ∨ n=0)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold recipient at *
  grind

theorem conflict (a t n : Nat) : (participant «rabbi-yonah» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-ammi» = true) ∧
    ((recipient «rabbi-yochanan-b-napacha» a t n ∧ recipient «rabbi-shimon-b-lakish» a t n) ↔ a=0 ∧ t=0 ∧ n=0) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold recipient at *
  grind

end Talmud.TribalPayment
