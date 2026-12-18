import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DawnSequence
open Catalog
set_option autoImplicit false

def stages (p : Person) (a b c d e : Nat) := p=«rabbi-chiyya» ∧ (a<b ∧ b<c ∧ c<d ∧ d<e)

def attribution5 : List String := ["[דִּלֹמָא.", "רִבִּי", "חִיָיא", "רוֹבָא", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא", "הֲווּ", "מְהַלְּכִין", "בְּהָדָא", "בִקְעַת", "אַרְבֵּל", "בַּקְּרִיצְתָּה", "רָאוּ", "אַיֶּלֶת", "הַשַּׁחַר", "שֶׁבָּקַע", "אוֹרָהּ.", "אָמַר", "רִבִּי", "חִיָא", "רוֹבָה", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא.", "בִּרְבִּי.", "כָּךְ", "הִיא", "גְאולָּתָן", "שֶׁל", "יִשְׂרָאֵל.", "בַּתְּחִילָּה", "קִימְעָא", "קִימְעָא.", "כָּל", "שֶׁהִיא", "הוֹלֶכֶת", "הִיא", "הוֹלֶכֶת", "וּמֵאִיר.", "מַאי", "טַעֲמָא.", "כִּי", "יוֹשֵׁב", "בַּחשֶׁךְ", "יְי", "אוֹר", "לִי.", "כַּךְ", "בַּתְּחִילָּה", "וּמָרְדֳּכַי", "יוֹשֵׁב", "בְּשַׁעַר", "הַמֶּלֶךְ.", "וְאָחַר", "כָּךְ", "וַיָּשָׁב", "מָרְדֳּכַי", "אֶל", "שַׁעַר", "הַמֶּלֶךְ.", "וְאָחַר", "כָּךְ", "וַיִּקַּח", "הָמָן", "אֶת", "הַלְּבוּשׁ", "וְאֶת", "הַסּוּס.", "וְאָחַר", "כָּךְ", "וּמָרְדֳּכַי", "יָצָא", "מִלִּפְנֵי", "הַמֶּלֶךְ", "בִּלְבוּשׁ", "מַלְכוּת.", "וְאָחַר", "כָּךְ", "לַיְּהוּדִים", "הָיְתָה", "אוֹרָה", "וְשִׂמְחָה."]

def participant (p : Person) : Bool :=
  if p = «shimon-b-chalafta» then decide ((attribution5.drop 4).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא"]) else
  if p = «mordekhai» then decide ((attribution5.drop 58).take 2 = ["וַיָּשָׁב", "מָרְדֳּכַי"]) else
  if p = «haman» then decide ((attribution5.drop 65).take 2 = ["וַיִּקַּח", "הָמָן"]) else
  false

theorem spacing (a b c d e : Nat) (x : stages «rabbi-chiyya» a b c d e) : (participant «shimon-b-chalafta» = true ∧
     participant «mordekhai» = true ∧
     participant «haman» = true) ∧
    (a+2≤c ∧ c+2≤e) := by
  refine ⟨by decide, ?_⟩
  unfold stages at *
  grind

theorem minimum (a b c d e : Nat) (x : stages «rabbi-chiyya» a b c d e) (y : e=a+4) : (participant «shimon-b-chalafta» = true ∧
     participant «mordekhai» = true ∧
     participant «haman» = true) ∧
    (b=a+1 ∧ c=a+2 ∧ d=a+3) := by
  refine ⟨by decide, ?_⟩
  unfold stages at *
  grind

end Talmud.DawnSequence
