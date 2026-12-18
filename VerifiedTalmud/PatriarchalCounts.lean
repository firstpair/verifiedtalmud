import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PatriarchalCounts
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 16:1:7.
MODELING: Joshua ben Levi’s cited aggadic totals, without substituting other divisions of Psalms. -/

def speech (p : Person) (passages : Nat) := p=«abraham» ∧ passages=175

def praise (p : Person) (songs : Nat) := p=«jacob» ∧ songs=147

def response (p : Person) (replies : Nat) := p=«aaron» ∧ replies=123

def attribution7 : List String := ["אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אֲנָא", "מִן", "יוֹמוֹי", "לָא", "אִיסְתַּכְּלִית", "בְּסִפְרָא", "דַאֲגַדְתָּא.", "אֶלָּא", "חַד", "זְמַן", "אִסְתַּכְּלִית.", "אַשְׁכְּחִית", "כָּתוּב", "בָּהּ.", "מֵאָה", "וְשִׁבְעִים", "וְחָמֵשׁ", "פַּרְשִׁיּוֹת", "שֶׁכָּתוּב", "בַּתּוֹרָה", "דִּבֵּר", "אֲמִירָה", "צִיוּוּי", "כְּנֶגֶד", "שְׁנוֹתָיו", "שֶׁלְאָבִינוּ", "אַבְרָהָם.", "דִּכְתִיב", "לַָקחְתָּ", "מַתָּנוֹת", "בָּאָדָם.", "וּכְתִיב", "הָאָדָם", "הַגָּדוֹל", "בָּעֲנָקִים.", "מֵאָה", "וְאַרְבָּעִים", "וְשִׁבְעָה", "מִזְמוֹרוֹת", "שֶׁכְּתוּבוֹת", "בַּתִּילִים", "כְּנֶגֶד", "שְׁנוֹתָיו", "שֶׁלְאָבִינוּ", "יַעֲקֹב.", "מְלַמֵּד", "שֶׁכָּל", "הַקִּילוּסִין", "שֶׁיִּשְׂרָאֵל", "מְקַלְּסִין", "לְהַקְּדוֹשׁ", "בָּרוּךְ", "הוּא", "כְּנֶגֶד", "שְׁנוֹתָיו", "שֶׁל", "יַעֲקֹב.", "שֶׁנֶּאֱמַר", "וְאַתָּה", "קָדוֹשׁ", "יוֹשֵׁב", "תְּהִלּוֹת", "יִשְׂרָאֵל.", "מֵאָה", "וְעֶשְׂרִים", "וּשְׁלֹשָׁה", "פָעַמִים", "שֶׁיִּשְׂרָאֵל", "עוֹנִין", "הַלֵּלוּיָהּ.", "כְּנֶגֶד", "שְׁנוֹתָיו", "שֶׁלְאַהֲרֹן.", "הַלְלוּ", "יָהּ", "הַלְלוּ", "אֵל", "בְּקָדְשׁוֹ", "לְאַהֲרֹן", "קְדוֹשׁוּ", "לְאַהֲרֹן", "קְדוֹשׁ", "יְי.", "אֲפִילוּ", "כֵן", "אֲנָא", "מִתְבְּעִית", "בַּלֵּילִיָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution7.drop 1).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem unevenSpacing (passages : Nat) (songs : Nat) (replies : Nat) : (participant «rabbi-yehoshua-b-levi» = true) ∧
    (speech «abraham» passages → praise «jacob» songs → response «aaron» replies → songs*2<passages+replies) := by
  refine ⟨by decide, ?_⟩
  unfold speech praise response at *
  grind

theorem bijectionDeficit (passages : Nat) (songs : Nat) (replies : Nat) : (participant «rabbi-yehoshua-b-levi» = true) ∧
    (speech «abraham» passages → praise «jacob» songs → response «aaron» replies → (passages-songs)+(songs-replies)=52) := by
  refine ⟨by decide, ?_⟩
  unfold speech praise response at *
  grind

end Talmud.PatriarchalCounts
