import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CoatCounts
open Catalog
set_option autoImplicit false

def coats (p : Person) (n c : Nat) := p=«rabbi-yose-b-chalafta» ∧ (0<n ∧ n≤c)

def attribution4 : List String := ["כדי.", "שֶׁיְּהוּ", "כְפוּלִים.", "וְקִיָימִינָהּ", "דְּלָא", "כְרִבִּי", "יוֹסֵה.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "לָא", "נְחַת", "לְבֵית", "וַועֲדָא.", "קָם", "עִם", "רִבִּי", "זְעוּרָא.", "אָמַר", "לֵיהּ.", "מַה", "חַדְתּוֹן", "[הֲוָה", "לְכוֹן", "בְּבֵי", "מִדְרָשָׁאַ]", "יוֹמָא", "דֵין.", "[אָמַר", "לֵיהּ.]", "בַּד.", "שֶׁיְּהוּ", "כְפוּלִים.", "וְקִיָימִינָהּ", "דְּלָא", "כְרִבִּי", "יוֹסֵי.", "דְּתַנֵּי.", "וְלִבְנֵי", "אַהֲרֹן", "תַּעֲשֶׂה", "כֻתֳּנוֹת.", "רַבָּנִן", "אָמְרֵי.", "שְׁתֵּי", "כֻתֳּנוֹת", "לְכָל", "אֶחָד", "וְאֶחָד.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "אֲפִילוּ", "כֻתּוֹנֶת", "אַחַת", "לְכָל", "אֶחָד", "וְאֶחָד.", "מַה", "טַעֲמָא", "דְרַבָּנִן.", "וְלִבְנֵי", "אַהֲרֹן", "תַּעֲשֶׂה", "כֻתֳּנוֹת.", "מַה", "טַעֲמָא", "דְרִבִּי", "יוֹסֵי.", "לְמֵאָה", "בְנֵי", "אַהֲרֹן", "תַּעֲשֶׂה", "כֻתּוֹנֶת.", "בַּד.", "שֶׁיְּהוּ", "חֲדָשִׁים.", "אִם", "אוֹמֵר", "אַתְּ", "שֶׁלֹּא", "יִלְבַּשׁ", "שְׁחָקִים.", "וְהָא", "תַנֵּי.", "וּלְבֵשָׁם.", "אֲפִילוּ", "שְׁחָקִים.", "רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "יָסָא.", "כְּמַחֲלוֹקֶת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution4.drop 7).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rav-zera» then decide ((attribution4.drop 18).take 2 = ["רִבִּי", "זְעוּרָא."]) else
  if p = «aaron» then decide ((attribution4.drop 71).take 3 = ["לְמֵאָה", "בְנֵי", "אַהֲרֹן"]) else
  if p = «hanania-reporting-yasa» then decide ((attribution4.drop 90).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  if p = «rabbi-assi» then decide ((attribution4.drop 93).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem gap (n c : Nat) (x : coats «rabbi-yose-b-chalafta» n c) : (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rav-zera» = true ∧
     participant «aaron» = true ∧
     participant «hanania-reporting-yasa» = true ∧
     participant «rabbi-assi» = true) ∧
    ((c<2*n ↔ c-n<n) ∧ (2*n≤c → coats «rabbi-yose-b-chalafta» n (c-n))) := by
  refine ⟨by decide, ?_⟩
  unfold coats at *
  grind

theorem hundred (c : Nat) : (participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rav-zera» = true ∧
     participant «aaron» = true ∧
     participant «hanania-reporting-yasa» = true ∧
     participant «rabbi-assi» = true) ∧
    ((coats «rabbi-yose-b-chalafta» 100 c ∧ c<200) ↔ 100≤c ∧ c-100≤99) := by
  refine ⟨by decide, ?_⟩
  unfold coats at *
  grind

end Talmud.CoatCounts
