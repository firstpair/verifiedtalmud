import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EphemeralMarker
open Catalog
set_option autoImplicit false

def exposure (p : Person) (d t : Nat) := p=«rebbi-justus-b-shunem» ∧ (t<d)

def attribution8 : List String := ["תַּנֵּי", "אֵין", "מְצַיְינִין", "עַל", "הַבָּשָׂר", "שֶׁמָּא", "יִתְאַכֵּל", "הַבָּשָׂר.", "רִבִּי", "יוּסְטֵי", "בַּר", "שׁוּנֵם", "בָּעֵא", "קוֹמֵי", "רִבִּי", "מָנָא", "וְלֹא", "נִמְצָא", "מְטַמֵּא", "אֶת", "הַטַּהֲרוֹת", "לְמַפְרֵעַ.", "אָמַר", "לֵיהּ", "מוּטָּב", "שֶׁיִּתְקַלְקְלוּ", "בוֹ", "לְשָׁעָה", "וְאַל", "יִתְקַלְקְלוּ", "בוֹ", "לְעוֹלָם."]

def participant (p : Person) : Bool :=
  if p = «mana-maaser-markers» then decide ((attribution8.drop 14).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem finite (d t : Nat) (h : exposure «rebbi-justus-b-shunem» d t) : (participant «mana-maaser-markers» = true) ∧
    (t+1≤d ∧ ¬exposure «rebbi-justus-b-shunem» d (t+d)) := by
  refine ⟨by decide, ?_⟩
  unfold exposure at *
  grind

theorem overhang (d t : Nat) (h : d≤t) : (participant «mana-maaser-markers» = true) ∧
    (¬exposure «rebbi-justus-b-shunem» d t ∧ ∀ k : Nat, ¬exposure «rebbi-justus-b-shunem» d (t+k)) := by
  refine ⟨by decide, ?_⟩
  unfold exposure at *
  grind

end Talmud.EphemeralMarker
