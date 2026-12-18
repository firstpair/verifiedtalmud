import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstLight
open Catalog
set_option autoImplicit false

def light (p : Person) (f n d : Nat) := p=«rabbi-levi» ∧ (f=12 ∧ n=12 ∧ d=12)

def attribution8 : List String := ["הָאֵשׁ.", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "נָזִּירָה", "שְׁלֹשִׁים", "וְשֵׁשׁ", "שָׁעוֹת", "שִׁימְּשָׁה", "אוֹתָהּ", "הָאוֹרָה", "שֶׁנִּבְרָאת", "בַּיּוֹם", "הָרִאשׁוֹן.", "שְׁתֵּים", "עֶשְׂרֵה", "בְּעֶרֶב", "שַׁבָּת", "וּשְׁתֵּים", "עֶשְׂרֵה", "בְלֵילֵי", "שַׁבָּת", "וּשְׁתֵּים", "עֶשְׂרֵה", "בְּשַׁבָּת.", "וְהָיָה", "אָדָם", "הָרִאשׁוֹן", "מַבִּיט", "בּוֹ", "מִסּוֹף", "הָעוֹלָם", "וְעַד", "סוֹפוֹ.", "כֵּיוָן", "שֶׁלֹּא", "פָּסְקָה", "הָאוֹרָה", "הִתְחִיל", "כָּל", "הָעוֹלָם", "כּוּלּוֹ", "מְשׁוֹרֵר", "שֶׁנֶּאֱמַר", "תַּחַת", "כָּל", "הַשָּׁמַיִם", "יִשְׁרֵהוּ.", "לְמִי", "שְׁאוֹרוֹ", "עַל", "כַּנְפוֹת", "הָאָרֶץ.", "כֵּיוָן", "שֶׁיָּצָת", "שַׁבָּת", "הִתְחִיל", "מְשַׁמֵּשׁ", "הַחוֹשֶׁךְ", "וּבָא.", "וְנִתְיָירֵא", "אָדָם", "וְאָמַר", "אִלּוּ", "הוּא", "שֶׁכָּתוּב", "בּוֹ", "הוּא", "יְשׁוּפְךָ", "רֹאשׁ", "וְאַתָּה", "תְשׁוּפֶנּוּ", "עָקֵב.", "שֶׁמָּא", "בָא", "לְנַשְּׁכֵנִי", "וְאָמַר", "אַךְ", "חוֹשֶׁךְ", "יְשׁוּפֵנִי.", "אָמַר", "רִבִּי", "לֵוִי", "בְּאוֹתָהּ", "הַשָּׁעָה", "זִימֵּן", "לוֹ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "שְׁנֵי", "רַעֲפִין", "וְהֶקִּישָׁן", "זֶה", "לָזֶה", "וְיָצָא", "מֵהֶן", "הָאוֹר.", "הֲדָא", "הוּא", "דִּכְתִיב", "וְלַילָה", "אוֹר", "בַּעֲדֵנִי.", "וּבֵירַךְ", "עָלֶיהָ", "בּוֹרֵא", "מְאוֹרֵי", "הָאֵשׁ.", "שְׁׁמוּאֵל", "אָמַר", "לְפִיכָךְ", "מְבָרְכִין", "עַל", "הָאֵשׁ", "בְּמוֹצָאֵי", "שַׁבָּתוֹת", "שְׁהִיא", "תְחִילַּת", "בְּרִיָיתָהּ."]

def participant (p : Person) : Bool :=
  if p = «nazira-first-light» then decide ((attribution8.drop 4).take 2 = ["רִבִּי", "נָזִּירָה"]) else
  if p = «adam» then decide ((attribution8.drop 27).take 2 = ["אָדָם", "הָרִאשׁוֹן"]) else
  if p = «book-of-job» then decide ((attribution8.drop 45).take 4 = ["תַּחַת", "כָּל", "הַשָּׁמַיִם", "יִשְׁרֵהוּ."]) else
  if p = «shmuel-(amora)» then decide ((attribution8.drop 110).take 2 = ["שְׁׁמוּאֵל", "אָמַר"]) else
  false

theorem division (f n d : Nat) (x : light «rabbi-levi» f n d) : (participant «nazira-first-light» = true ∧
     participant «adam» = true ∧
     participant «book-of-job» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (2*f=n+d ∧ f+n+d=36) := by
  refine ⟨by decide, ?_⟩
  unfold light at *
  grind

theorem midpoint (f n d : Nat) (x : light «rabbi-levi» f n d) (t : Nat) (h : 2*t=f+n+d) : (participant «nazira-first-light» = true ∧
     participant «adam» = true ∧
     participant «book-of-job» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (f<t ∧ t<f+n ∧ t-f=f+n-t) := by
  refine ⟨by decide, ?_⟩
  unfold light at *
  grind

end Talmud.FirstLight
