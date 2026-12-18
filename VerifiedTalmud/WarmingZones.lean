import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WarmingZones
open Catalog
set_option autoImplicit false

def warm (p : Person) (x t : Nat) := p=«rav-zera» ∧ (x≤t)

def attribution3 : List String := ["רִבִּי", "חֶלְבּוֹ", "רַב", "עָנָן", "בְּשֵׁם", "רַב.", "לֹא", "שָׁנוּ", "אֶלָּא", "עָלֶיהָ.", "הָא", "לְתוֹכָהּ", "לֹא.", "עַד", "אֵיכָן.", "עוּלָּא", "אָמַר.", "עַד", "שְׁלֹשָׁה.", "אָמַר", "רִבִּי", "מָנָא.", "עַד", "מָקוֹם", "שֶׁהוּא", "עוֹשֶׂה", "חָרִיץ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "מִפְּנֵי", "שֶׁהוּא", "שָׁלִיט", "בְּמָקוֹם", "שֶׁהַיָּד", "שׁוֹלֶטֶת.", "וַתְיָיא", "כַּיי", "דָּמַר", "רִבִּי", "זְִעִירָה", "בְשֵׁם", "רִבִּי", "יְהוּדָה.", "מוּתָּר", "לְהַפְשִׁיר", "בְּמָקוֹם", "שֶׁהַיָּד", "שׁוֹלֶטֶת.", "וְאָסוּר", "לְהַפְשִׁיר", "בְּמָקוֹם", "שֶׁאֵין", "הַיָּד", "שׁוֹלֶטֶת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((attribution3.drop 0).take 2 = ["רִבִּי", "חֶלְבּוֹ"]) else
  if p = «rav-anan» then decide ((attribution3.drop 2).take 2 = ["רַב", "עָנָן"]) else
  if p = «rav» then decide ((attribution3.drop 4).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «ulla» then decide ((attribution3.drop 15).take 2 = ["עוּלָּא", "אָמַר."]) else
  if p = «mana-stove» then decide ((attribution3.drop 20).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution3.drop 28).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «judah-warming» then decide ((attribution3.drop 44).take 2 = ["רִבִּי", "יְהוּדָה."]) else
  false

theorem boundary (x y t : Nat) (h : warm «rav-zera» x t) (k : ¬warm «rav-zera» y t) : (participant «rabbi-helbo» = true ∧
     participant «rav-anan» = true ∧
     participant «rav» = true ∧
     participant «ulla» = true ∧
     participant «mana-stove» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «judah-warming» = true) ∧
    (x<y ∧ x≤t ∧ t<y) := by
  refine ⟨by decide, ?_⟩
  unfold warm at *
  grind

theorem margin (x t k : Nat) (x₀ : warm «rav-zera» x t) : (participant «rabbi-helbo» = true ∧
     participant «rav-anan» = true ∧
     participant «rav» = true ∧
     participant «ulla» = true ∧
     participant «mana-stove» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «judah-warming» = true) ∧
    (¬warm «rav-zera» (x+k) t ↔ t-x<k) := by
  refine ⟨by decide, ?_⟩
  unfold warm at *
  grind

end Talmud.WarmingZones
