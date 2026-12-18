import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WeavingBody
open Catalog
set_option autoImplicit false

def bed (p : Person) (w m d : Prop) := p=«rabbi-yirmeyah» ∧ ((w → m ∧ ¬d) ∧ (¬w → d ∧ ¬m))

def attribution8 : List String := ["אֵי", "זוֹ", "הִיא", "מִיטָּה", "וְאֵי", "זֶה", "הוּא", "דַרְגֵּשׁ.", "אָמַר", "רִבִּי", "יִרְמְיָה", "כָּל", "שֶׁמְּסָרְגִין", "עַל", "גּוּפָהּ", "זוֹ", "הִיא", "מִיטָּה", "וְכָל", "שֶׁאֵין", "מְסָרְגִין", "עַל", "גּוּפָהּ", "זֶהוּ", "דַרְגֵּשׁ.", "וְהָא", "תַנִּינָן", "הַמִּיטָּה", "וְהָעֲרִסָה", "מִשֶּׁיִּשּׁוֹפָם", "בְּעוֹר", "הַדָּג.", "אִם", "מְסָרֵג", "הוּא", "עַל", "גּוּפָהּ", "לְאֵי", "זֶה", "דָבָר", "הוּא", "שָׁפָהּ.", "אָמַר", "רִבִּי", "אֶלְעָזָר", "תִּיפְתָּר", "בְּאִילֵּין", "עַרְסְתָא", "קֵיסַרְיְיתָא", "דְּאִית", "לָהֶן", "נְקָבִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution8.drop 42).take 3 = ["אָמַר", "רִבִּי", "אֶלְעָזָר"]) else
  false

theorem exclusive (w m d : Prop) (x : bed «rabbi-yirmeyah» w m d) : (participant «rabbi-elazar-b-pedat» = true) ∧
    ((m ↔ ¬d) ∧ (m ↔ w)) := by
  refine ⟨by decide, ?_⟩
  unfold bed at *
  grind

theorem rubbing (w m d r : Prop) (x : bed «rabbi-yirmeyah» w m d) (a : m) (b : r) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (w ∧ ¬(r → ¬w)) := by
  refine ⟨by decide, ?_⟩
  unfold bed at *
  grind

end Talmud.WeavingBody
