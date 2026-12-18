import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnointingContrast
open Catalog
set_option autoImplicit false

def contrast (p : Person) (l d : Prop) := p=«rebbi-simai» ∧ (l ∧ ¬d)

def attribution8 : List String := ["[מְנַיִין", "שֶׁהוּא", "מְחוּוָּר", "בַּעֲשֵׂה.", "אָמַר", "רִבִּי", "אֶלָעָזָר", "בְשֵׁם", "רִבִּי", "סִימַיי.", "לֹא", "נָתַתִּי", "מִמֶּנּוּ", "לְמֵת.", "מָה", "נָן", "קַיָימִין.", "אִם", "לְהָבִיא", "לוֹ", "אָרוֹן", "וְתַכְרִיכִין.", "לַחַי", "הוּא", "אָסוּר", "כָּל", "שֶׁכֵּן", "לָמֵת.", "וְאֵיזֶה", "דָבָר", "שֶׁמּוּתָּר", "לַחַי", "וְאָסוּר", "לַמֵּת.", "הֲוֵי", "אוֹמֵר.", "זוֹ", "סִיכָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution8.drop 5).take 2 = ["רִבִּי", "אֶלָעָזָר"]) else
  false

theorem exclude (l d : Prop) (h : ¬l) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (¬ contrast «rebbi-simai» l d ∧ ¬ contrast «rebbi-simai» l (¬d)) := by
  refine ⟨by decide, ?_⟩
  unfold contrast at *
  grind

theorem unique (l d : Prop) (x : contrast «rebbi-simai» l d) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (¬ contrast «rebbi-simai» d l ∧ (l ↔ ¬d)) := by
  refine ⟨by decide, ?_⟩
  unfold contrast at *
  grind

end Talmud.AnointingContrast
