import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CoWifeException
open Catalog
set_option autoImplicit false

def challenge (p : Person) (d e : Prop) := p=«rav-zera» ∧ ((d → e))

def attribution5 : List String := ["אָמַר", "רִבִּי", "זְעוּרָה", "קוֹמֵי", "רִבִּי", "מָנָא.", "יֵאוּת", "אָמַר", "רִבִּי", "יוֹסֵי", "עַד", "לֹא", "יַחֲזוֹר", "בָּהּ.", "אִילּוּ", "בִתּוֹ", "מִן", "הַנִּישּׂוּאִין", "בְּלֹא", "אַיילוֹנִית", "צָרָתָהּ", "אֲסוּרָה.", "מִפְּנֵי", "שֶׁנִּיתּוֹסַף", "לָהּ", "אַיילוֹנִית", "צָרָתָהּ", "מוּתֶּרֶת.", "אָמַר", "לֵיהּ.", "אַיילוֹנִית", "כְּמִי", "שֶׁאֵינָהּ", "בָּעוֹלָם.", "אִילּוּ", "שְׁתֵּי", "יְבָמוֹת", "אַחַת", "אַיילוֹנִית", "וְאַחַת", "שֶׁאֵינָהּ", "אַיילוֹנִית", "וּבָא", "הַיָּבָם", "וְחָלַץ", "לָהּ", "וּבָא", "עָלֶיהָ.", "שֶׁמָּא", "פָטַר", "בַּחֲבֵרָתָהּ", "כְּלוּם.", "הֲוֵי", "אַיילוֹנִית", "כְּמִי", "שֶׁאֵינָהּ", "בָּעוֹלָם."]

def participant (p : Person) : Bool :=
  if p = «mana-cowife-discussion» then decide ((attribution5.drop 4).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 8).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem counter (d e : Prop) (x : d) (k : ¬e) : (participant «mana-cowife-discussion» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬challenge «rav-zera» d e ∧ challenge «rav-zera» False e) := by
  refine ⟨by decide, ?_⟩
  unfold challenge at *
  grind

theorem test (d e : Prop) : (participant «mana-cowife-discussion» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((¬challenge «rav-zera» d e ↔ d ∧ ¬e) ∧ (¬d → challenge «rav-zera» d True ∧ challenge «rav-zera» d False)) := by
  refine ⟨by decide, ?_⟩
  unfold challenge at *
  grind

end Talmud.CoWifeException
