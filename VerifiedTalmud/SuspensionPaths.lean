import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SuspensionPaths
open Catalog
set_option autoImplicit false

def pending (p : Person) (d t : Nat) := p=«shimon-b-azzai» ∧ (1≤d ∧ d≤3 ∧ t<d)

def attribution1 : List String := ["משנה:", "אֵינָהּ", "מַסְפֶּקֶת", "לִשְׁתּוֹת", "עַד", "שֶׁפָּנֶיהָ", "מוֹרִיקוֹת", "וְעֵינֶיהָ", "בּוֹלְטוֹת", "וְהִיא", "מִתְמַלֵּאת", "גִּידִים", "וְהֵן", "אוֹמְרִים", "הוֹצִיאוּהָ", "הוֹצִיאוּהָ", "שֶׁלֹּא", "תְטַמֵּא", "אֶת", "הָעֲזָרָה.", "אִם", "יֵשׁ", "לָהּ", "זְכוּת", "הָיְתָה", "תוֹלָה", "לָהּ.", "יֵשׁ", "זְכוּת", "תּוֹלָה", "לָהּ", "שָׁנָה", "אַחַת", "יֵשׁ", "זְכוּת", "תּוֹלָה", "לָהּ", "שְׁתֵּי", "שָׁנִים", "יֵשׁ", "זְכוּת", "תּוֹלָה", "לָהּ", "שָׁלֹשׁ", "שָׁנִים.", "מִכָּן", "אוֹמֵר", "בֶּן", "עַזַּאי", "חַיָיב", "אָדָם", "לְלַמֵּד", "אֶת", "בִּתּוֹ", "תּוֹרָה", "שֶׁאִם", "תִּשְׁתֶּה", "תֵּדַע", "שֶׁהַזְּכוּת", "תּוֹלָה", "לָהּ.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "הַמְלַמֵּד", "אֶת", "בִּתּוֹ", "תוֹרָה", "מְלַמְּדָהּ", "תִּפְלוּת.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "רוֹצָה", "אִשָּׁה", "בְּקַב", "וְתִפְלוּת.", "מִתִּשְׁעָה", "קַבִּין", "וּפְרִישׁוּת.", "הוּא", "הָיָה", "אוֹמֵר", "חָסִיד", "שׁוֹטֶה", "רָשָׁע", "עָרוּם", "אִשָּׁה", "פְרוּשָׁה", "וּמַכּוֹת", "פְּרוּשִׁין", "הֲרֵי", "אֵילּוּ", "מְכַלֵּי", "עוֹלָם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution1.drop 61).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution1.drop 70).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem distinguishing (d t : Nat) (x : pending «shimon-b-azzai» d t) (y : t≥2) : (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (d=3 ∧ t=2) := by
  refine ⟨by decide, ?_⟩
  unfold pending at *
  grind

theorem options (t : Nat) : (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    ((pending «shimon-b-azzai» 1 t ∨ pending «shimon-b-azzai» 2 t ∨ pending «shimon-b-azzai» 3 t) ↔ t<3) := by
  refine ⟨by decide, ?_⟩
  unfold pending at *
  grind

end Talmud.SuspensionPaths
