import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FourteenthTiming
open Catalog
set_option autoImplicit false

def objection (p : Person) (s f v : Prop) := p=«rabbi-yonah» ∧ ((s → ¬f) ∧ (f → v))

def attribution14 : List String := ["וְהֶקְטֵר", "חֲלָבָיו.", "וְלֹא", "יָלִין", "חֵלֶב", "חַגִּי", "עַד", "בֹּקֶר.", "וְאֵימוֹרֵי", "חוֹל", "קְרֵיבִין", "בְּיוֹם", "טוֹב.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "קִיַימְתִּיהָ", "בְּשֶׁחָל", "אַרְבָּעָה", "עָשָׂר", "לִהְיוֹת", "בַּשַּׁבָּת.", "רִבִּי", "יוֹנָה", "בָעֵי.", "אִם", "בְּשֶׁחָל", "אַרְבָּעָה", "עָשָׂר", "לִהְיוֹת", "בַּשַּׁבָּת", "אֵין", "חֲגִיגָה", "בָאָה", "עִמּוֹ.", "אָמְרָה", "תוֹרָה.", "הַקְרִיבֵהוּ", "מִבְּעוֹד", "יוֹם.", "שֶׁלֹּא", "יְבוֹא", "לִידֵי", "בַּל", "תָּלִין.", "וְהָכָא.", "הַקְרִיבֵהוּ", "מִבְּעוֹד", "יוֹם.", "שֶׁלֹּא", "תָּבֹא", "לִידֵי", "בַּל", "תְּאַחֵר.", "אָמַר", "רִבִּי", "חִינְנָא.", "אִילּוּ", "עָבַר", "וְהֵבִיא", "שֶׁמָּא", "אֵינוֹ", "כָשֵׁר.", "מֵאַחַר", "שֶׁאִילּוּ", "עָבַר", "וְהֵבִיא", "כָּשֵׁר", "עוֹבֵר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution14.drop 14).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «hinena-fourteenth» then decide ((attribution14.drop 55).take 2 = ["רִבִּי", "חִינְנָא."]) else
  false

theorem difficulty (s f v : Prop) (x : objection «rabbi-yonah» s f v) (h : s ∧ v) : (participant «rabbi-abahu» = true ∧
     participant «hinena-fourteenth» = true) ∧
    (¬f ∧ ¬(v → f)) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

theorem exception (s v : Prop) : (participant «rabbi-abahu» = true ∧
     participant «hinena-fourteenth» = true) ∧
    ((objection «rabbi-yonah» s False v ∧ ¬objection «rabbi-yonah» s True v) ↔ s ∨ ¬v) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

end Talmud.FourteenthTiming
