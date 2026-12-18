import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PrayerContactInference
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:18.
MODELING: Use Huna's condition and the explanation that the uncleaned case entails bodily contact. Hold other requirements fixed. -/

def criterion (p : Person) (contact : Prop) (permitted : Prop) := p=«rav-huna» ∧ (permitted ↔ ¬contact)

def explanation (contact : Prop) (uncleaned : Prop) := uncleaned → contact

def attribution18 : List String := ["רַב", "הוּנָא", "אָמַר", "עוֹמֵד", "הוּא", "אָדָם", "עַל", "הַצּוֹאָה", "וּמִתְפַּלֵּל", "וּבִלְבַד", "שֶׁלֹּא", "יְהֵא", "בְשָׂרוֹ", "נוֹגֵעַ", "בַּצּוֹאָה.", "יָשַׁב", "וְלֹא", "קִינַּח", "אָסוּר.", "אָמַר", "רִבִּי", "מָנָא", "אַף", "עַל", "גַּב", "דְּלֹא", "אָמַר", "רִבִּי", "יוֹסֵי", "הָדָא", "מִילְתָא", "אָמַר", "דִּכְוָותָהּ", "דְּרַב", "הוּנָא", "אָמַר", "עוֹמֵד", "הוּא", "אָדָם", "עַל", "גַּבֵּי", "צוֹאָה", "וּמִתְפַּלֵּל", "וּבִלְבַד", "שֶׁלֹּא", "יְהֵא", "בְשָׂרוֹ", "נוֹגֵעַ", "בַּצּוֹאָה.", "יָשַׁב", "וְלֹא", "קִינַּח", "הֲרֵי", "בְשָׂרוֹ", "נוֹגֵעַ", "בַצּוֹאָה."]

def participant (p : Person) : Bool :=
  if p = «mana-prayer-contact» then decide ((attribution18.drop 20).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution18.drop 27).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem derivedRestriction (contact : Prop) (uncleaned : Prop) (permitted : Prop) : (participant «mana-prayer-contact» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (criterion «rav-huna» contact permitted → explanation contact uncleaned → uncleaned → ¬permitted) := by
  refine ⟨by decide, ?_⟩
  unfold criterion explanation at *
  grind

theorem reconstructingTheBridge (contact : Prop) (uncleaned : Prop) (permitted : Prop) : (participant «mana-prayer-contact» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (criterion «rav-huna» contact permitted → ((uncleaned → ¬permitted) ↔ explanation contact uncleaned)) := by
  refine ⟨by decide, ?_⟩
  unfold criterion explanation at *
  grind

end Talmud.PrayerContactInference
