import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SiftedWheat
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:1:4.
MODELING: Use Rav's replacement requirement for removed stones. Measure the lot and replacements by volume and assume the sifted quantity does not exceed the original. -/

def restore (p : Person) (lot : Nat) (removed : Nat) (replaced : Nat) := p=rav ∧ removed≤lot ∧ replaced=removed

def account (lot : Nat) (removed : Nat) (replaced : Nat) (finalLot : Nat) := removed≤lot ∧ finalLot=lot-removed+replaced

def attribution4 : List String := ["מָכַר", "לוֹ", "חִיטִּין", "יָפוֹת", "וְנִמְצְאוּ", "בְּרוּרוֹת.", "מַהוּ", "שֶׁיְּנַכֶּה", "לוֹ", "דְּמֵי", "אוֹתוֹ", "הָרוֹבַע.", "מִילֵּיהוֹן", "דְּרַבָּנִין", "אָמְרִין", "אֵינוֹ", "מְנַכֶּה", "לוֹ", "דְּמֵי", "אוֹתוֹ", "הָרוֹבַע.", "דְּאָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אַבָּא", "בַּר", "חִיָיא", "בְשֵׁם", "רַב", "הַבּוֹרֵר", "צְרוֹרוֹת", "מִתּוֹךְ", "חִיטִּין", "שֶׁל", "חֲבֵירוֹ", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חִטִּין", "יָפוֹת", "תַּחְתֵּיהֶן.", "בִּירֵר", "רוֹבַע", "אֶחָד", "וּמֶחֱצָה", "מַהוּ", "שֶיְּנַכֶּה", "לוֹ", "דְמֵי", "אוֹתוֹ", "הָרוֹבַע.", "רִבִּי", "חִינְנָא", "וְרִבִּי", "מָנָא.", "רִבִּי", "חִינְנָא", "אָמַר", "מְנַכֶּה", "לוֹ.", "רִבִי", "מָנָא", "אָמַר", "אֵינוֹ", "מְנַכֶּה", "לוֹ.", "דְּהוּא", "אָמַר", "לֵיהּ", "אִילּוּ", "יְהַבְתּוּן", "לִי", "הֲוֵינָא", "צְרַר", "לוֹן", "בְּסִירְקִי", "מַה", "דַהֲוָה", "זְבוּנָה", "חֲמִי", "הוּא", "זְבַן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((attribution4.drop 22).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rav-abba-b-hiyya» then decide ((attribution4.drop 26).take 3 = ["אַבָּא", "בַּר", "חִיָיא"]) else
  if p = «hinena-sifted-wheat» then decide ((attribution4.drop 57).take 3 = ["רִבִּי", "חִינְנָא", "אָמַר"]) else
  if p = «mana-grain-mixtures» then decide ((attribution4.drop 62).take 3 = ["רִבִי", "מָנָא", "אָמַר"]) else
  false

theorem conservationTest (lot : Nat) (removed : Nat) (replaced : Nat) (finalLot : Nat) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rav-abba-b-hiyya» = true ∧
     participant «hinena-sifted-wheat» = true ∧
     participant «mana-grain-mixtures» = true) ∧
    (account lot removed replaced finalLot → (restore rav lot removed replaced ↔ lot=finalLot)) := by
  refine ⟨by decide, ?_⟩
  unfold restore account at *
  grind

theorem shortfall (lot : Nat) (removed : Nat) (replaced : Nat) (finalLot : Nat) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rav-abba-b-hiyya» = true ∧
     participant «hinena-sifted-wheat» = true ∧
     participant «mana-grain-mixtures» = true) ∧
    (account lot removed replaced finalLot → replaced<removed → finalLot<lot ∧ lot-finalLot=removed-replaced) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.SiftedWheat
