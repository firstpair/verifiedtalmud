import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SecondCredit
open Catalog
set_option autoImplicit false

def account (p : Person) (d a l : Prop) := p=«rav-zera» ∧ ((d → a) ∧ (a → l))

def attribution8 : List String := ["וּמִפְּנֵי", "שֶׁהוּא", "מַקִּיף", "לוֹ", "פַּעַם", "שְׁנִיָיה", "נַעֲשֵׂית", "רִאשׁוֹנָה", "מִלְוָה.", "אָמַר", "רִבִּי", "לָעְזָר", "דְּרִבִּי", "יוּדָה", "הִיא", "וְרָאוּי", "לְתוֹבְעוֹ", "בְּרֹאשׁ", "הַשָּׁנָה.", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "זְעִירָא", "בְּמָמוֹן", "שֶׁהוּא", "רָאוּי", "לְהַאֲמִינוֹ.", "וּמִכֵּיוָן", "שֶׁהוּא", "רָאוּי", "לְתוֹבְעוֹ", "כְּמִי", "שֶהוּא", "רָאוּי", "לִיתֵּן", "לוֹ", "מָעוֹת.", "וְכָאן", "הוֹאִיל", "וְרָאוּי", "לִיתֵּן", "לוֹ", "מָעוֹת", "וְלֹא", "נָתַן", "נַעֲשֵׂית", "רִאשׁוֹנָה", "מִלְוָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution8.drop 10).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution8.drop 12).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  if p = «rabbi-abba» then decide ((attribution8.drop 19).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem chain (d a l : Prop) (x : account «rav-zera» d a l) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-abba» = true) ∧
    ((d → l) ∧ (¬l → ¬d ∧ ¬a)) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem limits (d : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-abba» = true) ∧
    (account «rav-zera» d True True ∧ (account «rav-zera» d False True ↔ ¬d)) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.SecondCredit
