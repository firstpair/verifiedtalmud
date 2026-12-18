import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ResumedObligation
open Catalog
set_option autoImplicit false

def returning (p : Person) (s e j : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬s ∨ e ∨ j)

def attribution18 : List String := ["תַּנֵּי.", "כָּל", "שָׁעָה", "שֶׁהוּא", "עוֹסֵק", "בְּמִילָה", "חוֹזֵר.", "בֵּין", "עַל", "צִיצִין", "הַמְעַכְּבִין", "אֶת", "הַמִּילָה", "בֵּין", "עַל", "הַצִּיצִין", "שֶׁאֵין", "מְעַכְּבִין", "אֶת", "הַמִּילָה.", "פֵּירַשׁ", "אֵינוֹ", "חוֹזֵר", "אֶלָּא", "עַל", "צִיצִין", "הַמְעַכְּבִין", "אֶת", "הַמִּילָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי", "אֲפִילוּ", "פֵּירַשׁ", "חוֹזֵר", "אֲפִילוּ", "עַל", "צִיצִין", "שֶׁאֵין", "מְעַכְּבִין", "אֶת", "הַמִּילָה.", "הֵיידָן", "רִבִּי", "יוֹסֵי", "הַהִיא", "דְתַנִּינָן", "תַּמָּן.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "יוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁלֶּחָג", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת.", "שָׁכַח", "וְהוֹצִיא", "אֶת", "הַלּוּלָב", "בִּרְשׁוּת", "הָרַבִּים", "פָּטוּר.", "מִפְּנֵי", "שֶׁהוֹצִיאוֹ", "בִרְשׁוּת.", "אַף", "בְּסַכִּין", "שֶׁלַּמִּילָה", "כֵן.", "אַף", "בְמַצָּה", "כֵן.", "מִן", "מַה", "דְאָמַר", "רִבִּי", "יוֹחָנָן", "דִּבְרֵי", "רִבִּי", "יוֹסֵה", "אֲפִילוּ", "פִּירַשׁ", "חוֹזֵר", "אֲפִילוּ", "עַל", "צִיצִין", "שֶׁאֵין", "מְעַכְּבִין", "אֶת", "הַמִּילָה.", "הָדָא", "אָמְרָה.", "אַף", "בְּסַכִּין", "שֶׁלַּמִּילָה", "כֵן", "אַף", "בְמַצָּה", "כֵן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution18.drop 51).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר."]) else
  false

theorem difference (s e : Prop) : (participant «rabbi-yose-b-chalafta» = true) ∧
    ((returning «rabbi-yochanan-b-napacha» s e True ∧ ¬ returning «rabbi-yochanan-b-napacha» s e False) ↔ s ∧ ¬e) := by
  refine ⟨by decide, ?_⟩
  unfold returning at *
  grind

theorem boundary (e j : Prop) : (participant «rabbi-yose-b-chalafta» = true) ∧
    ((returning «rabbi-yochanan-b-napacha» False e j ∧ ¬ returning «rabbi-yochanan-b-napacha» True e j) ↔ ¬e ∧ ¬j) := by
  refine ⟨by decide, ?_⟩
  unfold returning at *
  grind

end Talmud.ResumedObligation
