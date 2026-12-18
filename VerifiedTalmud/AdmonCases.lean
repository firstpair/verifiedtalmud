import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AdmonCases
open Catalog
set_option autoImplicit false

def endorsement (p : Person) (e n : Nat) := p=«rebbi-isaac-b-haqula» ∧ (e≤7 ∧ n≤7 ∧ e≤n)

def attribution6 : List String := ["רַב", "זְעִירָא", "רַב", "חֲנַנְאֵל", "בְּשֵׁם", "רַב", "זְעִירָה", "בְּשֵׁם", "אַבָּא", "בַּר", "יִרְמְיָה.", "שְׁנֵי", "דְבָרִים", "אָמַר", "חָנָן", "הֲלָכָה", "כְיוֹצֵא", "בוֹ.", "שִׁבְעָה", "דְבָרִים", "אָמַר", "אַדְמוֹן", "אֵין", "הֲלָכָה", "כְיוֹצֵא", "בוֹ.", "רִבִּי", "אַבָּא", "בַּר", "זַבְדָּא", "בְשֵׁם", "רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָה.", "בְּכָל", "מָקוֹם", "שֶׁשָּׁנִינוּ", "אָמַר", "רַבָּן", "גַּמְלִיאֵל.", "רוֹאֶה", "אֲנִי", "אֶת", "דִּבְרֵי", "אַדְמוֹן.", "הֲלָכָה", "כְיוֹצֵא", "בוֹ."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 0).take 2 = ["רַב", "זְעִירָא"]) else
  if p = «rav-chananel» then decide ((attribution6.drop 2).take 2 = ["רַב", "חֲנַנְאֵל"]) else
  if p = «rav» then decide ((attribution6.drop 3).take 3 = ["חֲנַנְאֵל", "בְּשֵׁם", "רַב"]) else
  if p = «rebbi-abba-b-jeremiah» then decide ((attribution6.drop 8).take 3 = ["אַבָּא", "בַּר", "יִרְמְיָה."]) else
  if p = «chanan-ben-avshalom» then decide ((attribution6.drop 13).take 2 = ["אָמַר", "חָנָן"]) else
  if p = «admon» then decide ((attribution6.drop 20).take 2 = ["אָמַר", "אַדְמוֹן"]) else
  if p = «rebbi-abba-b-zavida» then decide ((attribution6.drop 26).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rabban-gamliel» then decide ((attribution6.drop 39).take 2 = ["רַבָּן", "גַּמְלִיאֵל."]) else
  false

theorem conflict (e n : Nat) (h : endorsement «rebbi-isaac-b-haqula» e n) : (participant «rav-zera» = true ∧
     participant «rav-chananel» = true ∧
     participant «rav» = true ∧
     participant «rebbi-abba-b-jeremiah» = true ∧
     participant «chanan-ben-avshalom» = true ∧
     participant «admon» = true ∧
     participant «rebbi-abba-b-zavida» = true ∧
     participant «rabban-gamliel» = true) ∧
    ((n=0 → e=0) ∧ (0<e → 0<n)) := by
  refine ⟨by decide, ?_⟩
  unfold endorsement at *
  grind

theorem underdetermined (e : Nat) : (participant «rav-zera» = true ∧
     participant «rav-chananel» = true ∧
     participant «rav» = true ∧
     participant «rebbi-abba-b-jeremiah» = true ∧
     participant «chanan-ben-avshalom» = true ∧
     participant «admon» = true ∧
     participant «rebbi-abba-b-zavida» = true ∧
     participant «rabban-gamliel» = true) ∧
    ((endorsement «rebbi-isaac-b-haqula» e e ∧ endorsement «rebbi-isaac-b-haqula» e (e+1)) ↔ e<7) := by
  refine ⟨by decide, ?_⟩
  unfold endorsement at *
  grind

end Talmud.AdmonCases
