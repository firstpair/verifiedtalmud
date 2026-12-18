import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MelonRepeat
open Catalog
set_option autoImplicit false

def discovery (p : Person) (h v r : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((h → v ∧ r) ∧ (¬h → ¬r))

def attribution4 : List String := ["תָּרַם", "חָבִית", "וְנִמְצֵאת", "מְגוּלָּה.", "אֲבַטִּיחַ", "וְנִמְצָא", "נָקוּר", "תְּרוּמָה", "וְיַחְזוֹר", "וְיִתְרוֹם.", "רִבִּי", "יוּדָן", "בַּר", "פָּזִי", "רִבִּי", "שִׁמְעוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "לֹא", "אָסְרוּ", "אֶלָּא", "נָקוּר", "הָא", "לְכַתְּחִילָּה", "אָסוּר", "לִתְרוֹם.", "רִבִּי", "יַעֲקֹב", "דְּרוֹמָיָיה", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "לֹא", "מִסְתַּבְּרָא", "בְּשֶׁרָאוּ", "אוֹתוֹ", "נוֹקֵר.", "אָמַר", "לֵיהּ", "יוֹדֵעַ", "הוּא", "אִם", "הִטִּיל", "בּוֹ", "אִירֶס.", "חֲבֵרַיָּא", "בָּעוּן", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "מַה", "בֵינָהּ", "לְטָמֵא", "אָמַר", "לוֹן", "טָמֵא", "בְּעֵינוֹ", "הוּא", "שֶׁגָּרְמָה", "טוּמְאָה.", "בְּרַם", "הָכָא", "עָפָר", "הוּא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution4.drop 10).take 4 = ["רִבִּי", "יוּדָן", "בַּר", "פָּזִי"]) else
  if p = «simeon-melon-terumot» then decide ((attribution4.drop 14).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rebbi-jacob-the-southerner» then decide ((attribution4.drop 29).take 3 = ["רִבִּי", "יַעֲקֹב", "דְּרוֹמָיָיה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 33).take 4 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי", "לֹא"]) else
  false

theorem separate (h v r : Prop) (x : discovery «rabbi-yehoshua-b-levi» h v r) : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «simeon-melon-terumot» = true ∧
     participant «rebbi-jacob-the-southerner» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((r ↔ h) ∧ (r → v)) := by
  refine ⟨by decide, ?_⟩
  unfold discovery at *
  grind

theorem notEnough : (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «simeon-melon-terumot» = true ∧
     participant «rebbi-jacob-the-southerner» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (discovery «rabbi-yehoshua-b-levi» True True True ∧ discovery «rabbi-yehoshua-b-levi» False True False ∧ ¬discovery «rabbi-yehoshua-b-levi» True False True) := by
  refine ⟨by decide, ?_⟩
  unfold discovery at *
  grind

end Talmud.MelonRepeat
