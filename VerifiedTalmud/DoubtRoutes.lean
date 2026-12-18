import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DoubtRoutes
open Catalog
set_option autoImplicit false

def routes (p : Person) (d f h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → f) ∧ (h → f))

def attribution9 : List String := ["צִיבּוּר", "שֶׁנִּיטְמָא", "בִּסְפֵק", "רְשׁוּת", "הַיָּחִיד", "בַּפֶּסַח.", "רִבִּי", "הוֹשַׁעְיָה", "אָמַר.", "יִדְחֶה", "לַפֶּסַח", "שֵׁינִי.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מְשַׁלְּחִין", "אוֹתוֹ", "דֶּרֶךְ", "רְחוֹקָה.", "וְאַתְיָיא", "כַּיי", "דְאָמַר", "רִבִּי", "יוֹחָנָן.", "נִּיטְמָא", "טוּמְאַת", "הַתְּהוֹם", "מְשַׁלְּחִין", "אוֹתוֹ", "דֶּרֶךְ", "רְחוֹקָה.", "נָזִיר", "שֶׁנִּיטְמָא", "בִּסְפֵק", "רְשׁוּת", "הַיָּחִיד", "בַּפֶּסַח.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "יֵעָשֶׂה", "כִסְפֵיקָן.", "וְרִבִּי", "הוֹשַׁעְיָה", "אָמַר.", "יֵעָשֶׂה", "בְטוּמְאָה.", "אַף", "רִבִּי", "הוֹשַׁעְיָה", "רַבָּה", "מוֹדֵי", "שֶׁיַּעֲשׂוּ", "בִּסְפֵיקָן.", "לֹא", "אָמַר", "רִבִּי", "הוֹשַׁעְיָה", "אָלָּא", "לְחוּמָרִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution9.drop 6).take 3 = ["רִבִּי", "הוֹשַׁעְיָה", "אָמַר."]) else
  false

theorem combine (d f h : Prop) (x : routes «rabbi-yochanan-b-napacha» d f h) (q : ¬f) : (participant «rabbi-oshaya» = true) ∧
    (¬d ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  unfold routes at *
  grind

theorem reverse (d f : Prop) : (participant «rabbi-oshaya» = true) ∧
    ((routes «rabbi-yochanan-b-napacha» d f True ∧ ¬d) ↔ f ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  unfold routes at *
  grind

end Talmud.DoubtRoutes
