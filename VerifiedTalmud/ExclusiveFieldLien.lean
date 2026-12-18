import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExclusiveFieldLien
open Catalog
set_option autoImplicit false

def route (p : Person) (e f a b : Prop) := p=«rabbi-elazar-b-pedat» ∧ (a ∧ (b ↔ f ∧ ¬e))

def attribution4 : List String := ["הַמְּשַׁעְבֵּד", "שָׂדֶה", "לְאִשְׁתּוֹ", "וְהָלַךְ", "וּמְכָרָהּ", "אִם", "רָצָת", "לִגְבּוֹת", "מִמֶּנּוּ", "גּוֹבָה", "מִשְּׁאָר", "נְכָסִים", "גּוֹבָה.", "אָמַר", "רִבִּי", "הִילָא", "הוֹרֵי", "רִבִּי", "לָעְזָר", "כָּהֵן", "תַּנַּיָיא.", "חֲבֵרַיָיא", "בְּעַיָין", "לֹא", "תִגְבֶּה", "אֶלָּא", "מִנְּכָסִין", "מְשׁוּעֲבָּדִין.", "אָמַר", "לוֹן", "רִבִּי", "יוֹסֵי", "בְּנֵי", "חוֹרִין", "לְפָנֶיהָ", "וְאַתְּ", "אָמְרָת", "מְשׁוּעֲבָּדִין.", "מַתְנִיתָא", "בְּשֶׁלֹּא", "אָמַר", "לָהּ", "לֹא", "יְהֵא", "לָךְ", "פֵּירָעוֹן", "אֶלָּא", "מִזֶּה.", "אֲבָל", "אִם", "אָמַר", "לָהּ", "לֹא", "יְהֵא", "לָךְ", "פֵּירָעוֹן", "אֶלָּא", "מִזֶּה", "אֵינָהּ", "גּוֹבָה", "אֶלָּא", "מִמֶּנָּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((attribution4.drop 14).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 30).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem choice (e f a b : Prop) (h : route «rabbi-elazar-b-pedat» e f a b) : (participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (((a ∧ b) ↔ f ∧ ¬e)) := by
  refine ⟨by decide, ?_⟩
  unfold route at *
  grind

theorem diagnose (e f a b : Prop) (h : route «rabbi-elazar-b-pedat» e f a b) (k : f) : (participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((a ∧ ¬b ↔ e)) := by
  refine ⟨by decide, ?_⟩
  unfold route at *
  grind

end Talmud.ExclusiveFieldLien
