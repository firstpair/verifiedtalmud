import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EleventhStatus
open Catalog
set_option autoImplicit false

def generation (p : Person) (f v : Prop) := p=«shimon-bar-yochai» ∧ v ∨ p=«rabbi-elazar-b-shimon» ∧ (v ↔ f)

def attribution8 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֶׁם", "רִבִּי", "יֹאשַׁיָּה.", "דּוֹר", "אַחַד", "עָשָׂר", "שֶׁבְּמַמְזֵר", "כְּרִבִּי", "שִׁמְעוֹן", "כָּשֵׁר.", "וְלֹא", "דָרַשׁ", "עֲשִׂירִי.", "תַּנֵּי.", "רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "דּוֹר", "אַחַד", "עָשָׂר", "שֶׁבְּמַמְזֵר", "זְכָרִים", "אֲסוּרִין", "נְקֵיבוֹת", "מוּתָּרוֹת.", "אַף", "הָכָא", "זְכָרִים", "אֲסוּרִין", "נְקֵיבוֹת", "מוּתָּרוֹת.", "רִבִּי", "שְׁמוּאֵל", "בְּרֵיהּ", "דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "אָמַר.", "אַתְיָא", "דְּרִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "כְּרִבִּי", "מֵאִיר.", "כְּמַה", "דְרִבִּי", "מֵאִיר", "אָמַר.", "גְּזֵירָה", "שָׁוָה", "בְּמָקוֹם", "שֶׁכָּתוּב.", "כֵּן", "רִבִּי", "[", "]", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "גְּזֵירָה", "שָׁוָה", "בְּמָקוֹם", "שֶׁכָּתוּב.", "מַה", "לְהַלָּן", "זְכָרִים", "אֲסוּרִין", "וּנְקֵיבוֹת", "מוּתָּרוֹת.", "אַף", "הָכָא", "זְכָרִים", "אֲסוּרִין", "וּנְקֵיבוֹת", "מוּתָּרוֹת.", "מֵעַתָּה", "אֲפִילוּ", "מִיָּד.", "בִּלְבַד", "מֵעֲשִׂירִי", "וּלְמַעֲלָן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((attribution8.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yoshiah» then decide ((attribution8.drop 5).take 2 = ["רִבִּי", "יֹאשַׁיָּה."]) else
  if p = «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» then decide ((attribution8.drop 37).take 7 = ["רִבִּי", "שְׁמוּאֵל", "בְּרֵיהּ", "דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution8.drop 40).take 4 = ["דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-meir» then decide ((attribution8.drop 50).take 2 = ["כְּרִבִּי", "מֵאִיר."]) else
  false

theorem common (f v : Prop) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-meir» = true) ∧
    ((generation «shimon-bar-yochai» f v ∧ generation «rabbi-elazar-b-shimon» f v) ↔ f ∧ v) := by
  refine ⟨by decide, ?_⟩
  have distinct : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold generation at *
  grind

theorem test (f v : Prop) (x : generation «shimon-bar-yochai» f v ∨ generation «rabbi-elazar-b-shimon» f v) (h : ¬v) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-meir» = true) ∧
    (¬f ∧ ¬generation «shimon-bar-yochai» f v) := by
  refine ⟨by decide, ?_⟩
  have distinct : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold generation at *
  grind

end Talmud.EleventhStatus
