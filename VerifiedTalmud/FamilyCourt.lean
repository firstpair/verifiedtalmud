import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FamilyCourt
open Catalog
set_option autoImplicit false

def service (k d v : Nat) := (k≤d ∧ k≤v ∧ v<d)

def attribution9 : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "זֹאת", "אוֹמֶרֶת", "הָיָה", "עוֹמֵד", "וּמַקְרִיב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "וְנוֹדַע", "שֶׁהוּא", "בֶּן", "גְּרוּשָׁה", "אוֹ", "בֶן", "חֲלוּצָה", "שֶׁעֲבוֹדָתוֹ", "כְּשֵׁירָה", "עַד", "שֶׁיִּיפָּסֵל", "בְבֵית", "דִּין.", "הָדָא", "אָמְרָה", "סָפֵק", "טָמֵא", "סָפֵק", "בַּעַל", "מוּם", "עֲבוֹדָתוֹ", "כְשֵׁירָה.", "דְּאַת", "מְדַמֵּי", "לֵיהּ", "לְבֶן", "גְּרוּשָׁה", "לְבֶן", "חֲלוּצָה.", "אֲבָל", "אִם", "מְדַמֵּי", "לְבַעַל", "מוּם", "עֲבוֹדָתוֹ", "פְסוּלָה.", "וּמִקְוֶה", "לֹא", "סָפֵק", "הוּא.", "אָמַר", "רִבִּי", "חֲנִינָא", "זֹאת", "אוֹמֶרֶת", "פְּסוּל", "מִשְׁפָּחָה", "צָרִיךְ", "בֵּית", "דִּין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 1).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution9.drop 52).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  false

theorem interval (k d v : Nat) (x : service k d v) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (k<d ∧ 1≤d-k ∧ ¬service k d d) := by
  refine ⟨by decide, ?_⟩
  unfold service at *
  grind

theorem deferral (k d v t : Nat) (x : service k d v) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (service k (d+t) v ∧ (service k d (v+t) ↔ t<d-v)) := by
  refine ⟨by decide, ?_⟩
  unfold service at *
  grind

end Talmud.FamilyCourt
