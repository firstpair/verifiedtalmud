import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FlavorOrder
open Catalog
set_option autoImplicit false

def flavor (p : Person) (i d : Prop) := p=«rabbi-shimon-b-lakish» ∧ (d ↔ i) ∨ p=«rabbi-yochanan-b-napacha» ∧ d

def attribution8 : List String := ["כָּל", "נוֹתְנֵי", "טַעַם", "בֵּין", "לִשְׁבָח", "בֵּין", "לִפְגָּם", "אָסוּר", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "לִשְׁבָח", "אָסוּר", "לִפְגָּם", "מוּתָּר.", "אָמָר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מַה", "פְלִיגִין", "בְּשֶׁהִשְׁבִּיחַ", "וְאַחַר", "כָּךְ", "פָּגַם.", "אֲבָל", "פָּגַם", "וְאַחַר", "כָּךְ", "הִשְׁבִּיחַ", "אַף", "רִבִּי", "מֵאִיר", "מוֹדֶה.", "רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיה", "הִיא", "פָגַם", "הִיא", "הִשְׁבִּיחַ.", "הִיא", "הִשְׁבִּיחַ", "הִיא", "פָגַם", "הִיא", "הַמַּחְלוֹקֶת.", "תַּמָּן", "תַּנִינָן", "שְׂעוֹרִים", "שֶׁנָּפְלוּ", "לְתוֹךְ", "בּוֹר", "שֶׁל", "מַיִם", "אַף", "עַל", "פִּי", "שֶׁהִבְאִישׁוּ", "מֵימָיו", "מֵימָיו", "מוּתָּרִין.", "הָדָא", "מַתְנִיתִין", "מַה", "הִיא.", "רִבִּי", "יוֹחָנָן", "אָמַר", "בְמַחְלוֹקֶת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "דִּבְרֵי", "הַכֹּל.", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "אָמַר", "אִילֵּין", "שְׁמוּעָתָא", "הָכָא.", "רִבִּי", "יוֹחָנָן", "בְמַחְלוֹקֶת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "דִּבְרֵי", "הַכֹּל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution8.drop 8).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  if p = «shimon-bar-yochai» then decide ((attribution8.drop 11).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution8.drop 83).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem identify (i d : Prop) (x : flavor «rabbi-shimon-b-lakish» i d ∨ flavor «rabbi-yochanan-b-napacha» i d) (q : ¬d) : (participant «rabbi-meir» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (¬i ∧ flavor «rabbi-shimon-b-lakish» i d ∧ ¬flavor «rabbi-yochanan-b-napacha» i d) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold flavor at *
  grind

theorem separate (i d : Prop) : (participant «rabbi-meir» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((flavor «rabbi-shimon-b-lakish» i d ∧ flavor «rabbi-yochanan-b-napacha» i d) ↔ i ∧ d) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold flavor at *
  grind

end Talmud.FlavorOrder
