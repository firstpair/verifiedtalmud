import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PaternalVowLimit
open Catalog
set_option autoImplicit false

def limit (p : Person) (h v a : Prop) := p=«rabbi-meir» ∧ ((a ↔ h ∧ ¬v))

def attribution3 : List String := ["הָאִישׁ", "מַדִּיר", "וְהָאִישׁ", "מְגַלֵּחַ.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "מֵאִיר.", "כֹדֹ", "דְּבָרִים", "מְקוּלֵּי", "בֵּית", "שַׁמַּי", "וּמְחוּמְרֵי", "בֵּית", "הִלֵּל", "וְזֶה", "אֶחָד", "מֵהֶן.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "אֵין", "הָאִישׁ", "מַדִּיר", "אֶת", "בְּנוֹ", "בַּנָּזִיר.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "מַדִּיר", "בְּנוֹ", "בַּנָּזִיר.", "תַּנֵּי", "בְנִיזְרֵי", "מֵרֶחֶם.", "אִית", "דְּבָעֵי", "מֵימַר.", "עַד", "שֶׁיָּבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "אִית", "דְּבָעֵי", "מֵימַר.", "עַד", "שֶׁיָּבוֹא", "לְעוֹנַת", "נְדָרִים.", "הַכֹּל", "מוֹדִין", "שֶׁאִם", "יָבוֹא", "לְעוֹנַת", "נְדָרִים", "שֶׁאֵינוֹ", "מַזִּירוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 4).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem shared (v a : Prop) (x : limit «rabbi-meir» True v a) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((¬a ↔ v) ∧ ¬(a ∧ v)) := by
  refine ⟨by decide, ?_⟩
  unfold limit at *
  grind

theorem diverge (v a b : Prop) (x : limit «rabbi-meir» True v a) (y : limit «rabbi-meir» False v b) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((a ∧ ¬b) ↔ ¬v) := by
  refine ⟨by decide, ?_⟩
  unfold limit at *
  grind

end Talmud.PaternalVowLimit
