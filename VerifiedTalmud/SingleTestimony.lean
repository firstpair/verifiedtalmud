import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SingleTestimony
open Catalog
set_option autoImplicit false

def witness (s w l : Prop) := (s ∧ (w ↔ l))

def attribution4 : List String := ["מַה", "דְרִבִּי", "יוֹסֵי", "אָמַר.", "פְּלוֹנִי", "אָכַל", "חֵלֶב", "וְהִתְרֵיתִי", "בוֹ.", "אֵינוֹ", "לוֹקֶה.", "אָמַר", "לוֹ", "אֶחָד.", "נָזִיר.", "וְהָיָה", "נוֹהֵג", "בִּנְזִירוּת", "עַל", "פִּיו.", "וְשָׁתָה", "יַיִן", "וְנִיטְמָא", "לַמֵּתִים", "וְהִתְרוּ", "בוֹ", "שְׁנַיִם", "לוֹקֶה.", "עִיקָּר", "עֵידוּתוֹ", "לֹא", "בְעֵד", "אֶחָד", "הוּא.", "מַה", "דְרִבִּי", "מָנָא", "אָמַר.", "פְּלֹנִית", "כֹּהֶנֶת", "וְזִינָת", "וּבָא", "עָלֶיהָ", "בַּעֲלָהּ", "כֹּהֵן", "וְהִתְרֵיתִי", "בוֹ.", "אֵינוֹ", "לוֹקֶה.", "נִסְתְּרָה", "בִפְנֵי", "שְׁנַיִם.", "אָמַר", "אֶחָד", "מֵהֶם.", "אֲנִי", "רְאִיתִיהָ", "שֶׁנִּיטְמֵאת.", "וּבָא", "עָלֶיהָ", "בַעֲלָהּ.", "וְהִתְרוּ", "בוֹ", "שְׁנַיִם", "לוֹקֶה.", "וְעִיקָּר", "עֵדוּתוֹ", "לֹא", "בְעֵד", "אֶחָד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 1).take 2 = ["דְרִבִּי", "יוֹסֵי"]) else
  if p = «mana-nazir-testimony» then decide ((attribution4.drop 35).take 2 = ["דְרִבִּי", "מָנָא"]) else
  false

theorem distinguish (s w l : Prop) (x : witness s w l) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-nazir-testimony» = true) ∧
    ((s ∧ ¬l ↔ ¬w) ∧ (l → s ∧ w)) := by
  refine ⟨by decide, ?_⟩
  unfold witness at *
  grind

theorem counter (s w l : Prop) (x : witness s w l) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-nazir-testimony» = true) ∧
    (witness s (¬w) (¬l) ∧ ¬witness s (¬w) l) := by
  refine ⟨by decide, ?_⟩
  unfold witness at *
  grind

end Talmud.SingleTestimony
