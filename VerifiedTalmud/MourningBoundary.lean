import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MourningBoundary
open Catalog
set_option autoImplicit false

def ready (p : Person) (d : Nat) := p=«rabbi-ammi» ∧ (30≤d)

def attribution3 : List String := ["רִבִּי", "אִמִּי", "הֲוָה", "לֵיהּ", "עוֹבְדָא", "וְגִילַּח", "יוֹם", "שְׁלֹשִׁים.", "[וְאֶחָד", "רִבִּי]", "הֲוָה", "לֵיהּ", "עוֹבְדָא", "וְגִילַּח", "יוֹם", "שְׁלֹשִׁים", "וְאֶחָד.", "אָמַר", "רִבִּי", "זְרִיקָן.", "מִן", "מַתְנִיתָן", "יְלַף", "לָהּ", "רִבִּי", "אִמִּי.", "דְּתַנִּינָן", "תַּמָּן.", "מִי", "שֶׁנָּזַר", "שְׁתֵּי", "נְזִירִיּוֹת", "מְגַלֵּחַ", "אֶת", "הָרִאשֹׁונָה", "יוֹם", "שְׁלשִׁים", "וְאֶחָד", "וְאֶת", "הַשְּׁנִיָיה", "יוֹם", "שִׁשִּׁים", "וְאֶחָד.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תַּמָּן", "לְשֶׁעָבַר", "וְהָכָא", "כַּתְּחִילָּה.", "רִבִּי", "יִרְמְיָה", "הוֹרֵי", "לְרִבִּי", "יִצְחָק", "עַטּוֹשִׁיָיא.", "וְאִית", "דְּאָמְרֵי.", "לְרִבִּי", "חִיָיה", "בְּרֵיהּ", "דְּרִבִּי", "יִצְחָק", "עַטּוֹשִׁיָא.", "לְגַלֵּחַ", "יוֹם", "שְׁלֹשִׁים", "מִן", "מַתְנִיתָן.", "שְׁמוֹנַת", "יָמִים", "קוֹדֶם", "לָרֶגֶל", "בָּטְלוּ", "מִמֶּנּוּ", "גְּזֵירַת", "שְׁלֹשִׁים.", "הִיא", "שְׁמִינִי", "הִיא", "שְׁלֹשִׁים.", "אָמַר", "רִבִּי", "יוֹסֵה.", "שַׁנְיָיא", "הִיא", "תַּמָּן", "שֶׁמִּפְּנֵי", "כְבוֹד", "הָרֶגֶל", "הִתִּירוּ.", "תֵּדַע", "לָךְ", "שֶׁהִיא", "כֵן.", "דְּאָמַר", "רִבִּי", "חֶלְבּוֹ", "רַב", "חוּנָה", "בְשֵׁם", "רַב.", "חָל", "יוֹם", "שְׁמִינִי", "שֶׁלּוֹ", "לִהְיוֹת", "בַּשַּׁבָּת", "מְגַלֵּחַ", "עֶרֶב", "שַׁבָּת.", "אִין", "תֵּימַר", "שֶׁלֹּא", "מִפְּנֵי", "הָרֶגֶל", "הִתִּירוּ.", "מֵעַתָּה", "אֲפִילוּ", "חָל", "יוֹם", "שְׁלֹשִׁים", "שֶׁלּוֹ", "לִהְיוֹת", "בַּשַּׁבָּת", "מְגַלֵּחַ", "עֶרֶב", "שַׁבָּת.", "וְעוֹד", "מִן", "הָדָא", "דְתַנֵּי.", "עַל", "כָּל", "הַמֵּתִים", "הוּא", "שׁוֹלֵל", "לְאַחַר", "שִׁבְעָה", "וּמְאַחֶה", "לְאַחַר", "שְׁלֹשִׁים.", "וְיִשְׁלוֹל", "יוֹם", "שִׁבְעָה", "וִיאַחֶה", "יוֹם", "שְׁלֹשִׁים.", "אָמַר", "רִבִּי", "חַגַּי.", "דִּיהֲוֶה", "שְׁמַעְתָּא", "כֵן", "וּשְׁמַעְתָּא", "כֵן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((attribution3.drop 18).take 2 = ["רִבִּי", "זְרִיקָן."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 44).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution3.drop 50).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-isaac-atoshiyya» then decide ((attribution3.drop 53).take 3 = ["לְרִבִּי", "יִצְחָק", "עַטּוֹשִׁיָיא."]) else
  if p = «rebbi-hiyya-b-rebbi-isaac-from-atoshia» then decide ((attribution3.drop 58).take 6 = ["לְרִבִּי", "חִיָיה", "בְּרֵיהּ", "דְּרִבִּי", "יִצְחָק", "עַטּוֹשִׁיָא."]) else
  if p = «rabbi-helbo» then decide ((attribution3.drop 96).take 2 = ["רִבִּי", "חֶלְבּוֹ"]) else
  if p = «rav-huna» then decide ((attribution3.drop 98).take 2 = ["רַב", "חוּנָה"]) else
  if p = «rav» then decide ((attribution3.drop 100).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-haggai» then decide ((attribution3.drop 149).take 2 = ["רִבִּי", "חַגַּי."]) else
  false

theorem interval (d : Nat) : (participant «rabbi-zerika» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-isaac-atoshiyya» = true ∧
     participant «rebbi-hiyya-b-rebbi-isaac-from-atoshia» = true ∧
     participant «rabbi-helbo» = true ∧
     participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rabbi-haggai» = true) ∧
    ((ready «rabbi-ammi» d ∧ d<31) ↔ d=30) := by
  refine ⟨by decide, ?_⟩
  unfold ready at *
  grind

theorem anticipation (d : Nat) (x : ready «rabbi-ammi» d) : (participant «rabbi-zerika» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-isaac-atoshiyya» = true ∧
     participant «rebbi-hiyya-b-rebbi-isaac-from-atoshia» = true ∧
     participant «rabbi-helbo» = true ∧
     participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rabbi-haggai» = true) ∧
    (¬ready «rabbi-ammi» (d-1) ↔ d=30) := by
  refine ⟨by decide, ?_⟩
  unfold ready at *
  grind

end Talmud.MourningBoundary
