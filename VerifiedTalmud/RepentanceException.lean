import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RepentanceException
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:7:3.
MODELING: Compare the first reading of Rabbi’s exceptions with Yohanan’s report that repentance is necessary. Special marks any of the three named categories. Restrict to the Day of Atonement. -/

def initial (p : Person) (special : Prop) (repents : Prop) (atoned : Prop) := p=rabi ∧ (atoned ↔ ¬special ∨ repents)

def condition (p : Person) (repents : Prop) (atoned : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (atoned → repents)

def attribution3 : List String := ["רִבִּי", "אוֹמֵר.", "עַל", "כָּל", "עֲבֵירוֹת", "שֶׁבַּתּוֹרָה", "יוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "חוּץ", "מִן", "הַפּוֹרֵק", "עוֹל", "וְהַמֵּיפֵר", "בְּרִית", "וְהַמְגַלֶּה", "פָנִים", "בַּתּוֹרָה.", "אִם", "עָשָׂה", "תְשׁוּבָה", "מִתְכַּפֵּר", "לוֹ.", "וְאִם", "לָאו", "אֵינוֹ", "מִתְכַּפֵּר", "לוֹ.", "רִבִּי", "זְבִידָא", "אָמַר.", "רִבִּי", "יָסָא", "מַקְשֶׁי.", "מִיסְבּוֹר", "סְבַר", "רִבִּי", "שֶׁיוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "בְּלֹא", "תְשׁוּבָה.", "רִבִּי", "אַשְׁיָין", "רִבִּי", "יוֹנָה", "רִבִּי", "בָּא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מוֹדֶה", "רִבִּי", "שֶׁאֵין", "יוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "אֶלָּא", "בִתְשׁוּבָה.", "הָא", "מִיתָה", "מְכַפֶּרֶת", "בְּלֹא", "תְשׁוּבָה.", "תַּנֵּי.", "יוֹם", "מִיתָה", "כְיוֹם", "תְּשׁוּבָה.", "מָאן", "תַּנִּינָתָהּ.", "רִבִּי.", "הֲוֵוי", "הָדָא", "הִיא", "דְתַנִּינָן.", "מִיתָה", "וְיוֹם", "הַכִּפּוּרִים", "מְכַפְּרִין", "עִם", "הַתְּשׁוּבָה.", "דְּלֹא", "כְרִבִּי."]

def participant (p : Person) : Bool :=
  if p = «zevida-on-yasas-question» then decide ((attribution3.drop 28).take 2 = ["רִבִּי", "זְבִידָא"]) else
  if p = «rabbi-assi» then decide ((attribution3.drop 31).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rebbi-ashian» then decide ((attribution3.drop 42).take 2 = ["רִבִּי", "אַשְׁיָין"]) else
  if p = «rabbi-yonah» then decide ((attribution3.drop 44).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-abba» then decide ((attribution3.drop 46).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution3.drop 48).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem faultLine (special : Prop) (repents : Prop) (atoned : Prop) : (participant «zevida-on-yasas-question» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rebbi-ashian» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    (initial rabi special repents atoned → (¬condition «rabbi-yochanan-b-napacha» repents atoned ↔ ¬special ∧ ¬repents)) := by
  refine ⟨by decide, ?_⟩
  unfold initial condition at *
  grind

theorem limitsOfAgreement (special : Prop) (repents : Prop) (atoned : Prop) : (participant «zevida-on-yasas-question» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rebbi-ashian» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    (special → initial rabi special repents atoned → condition «rabbi-yochanan-b-napacha» repents atoned ∧ condition «rabbi-yochanan-b-napacha» True False ∧ ¬initial rabi special True False) := by
  refine ⟨by decide, ?_⟩
  unfold initial condition at *
  grind

end Talmud.RepentanceException
