import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ResidualOwnership
open Catalog
set_option autoImplicit false

def correction (p : Person) (b c s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (b ∧ (b ↔ c) ∧ ¬(b ∧ s))

def attribution6 : List String := ["תַּמָּן", "תַּנִּינָן", "הִרְכִּינָהּ", "וּמִיצָּת", "הֲרֵי", "הִיא", "שֶׁל", "מוֹכֵר.", "אָמַר", "רִבִּי", "יוֹחָנָן", "לֵית", "כָּאן", "שֶׁל", "מוֹכֵר", "אֶלָּא", "שֶׁל", "לוֹקֵחַ", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר", "מִשּׁוּם", "יִיאוּשׁ.", "וְאַף", "בְּקוֹדֶשׁ", "כֵּן.", "אָתָא", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וְאַף", "בְּקוֹדֶשׁ", "כֵּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((attribution6.drop 23).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר"]) else
  if p = «rabbi-abahu» then decide ((attribution6.drop 33).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem consequence (b c s : Prop) (x : correction «rabbi-yochanan-b-napacha» b c s) : (participant «rabbi-yitzhak-b-elazar» = true ∧
     participant «rabbi-abahu» = true) ∧
    (c ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold correction at *
  grind

theorem conflict (b c s : Prop) (x : correction «rabbi-yochanan-b-napacha» b c s) : (participant «rabbi-yitzhak-b-elazar» = true ∧
     participant «rabbi-abahu» = true) ∧
    (¬correction «rabbi-yochanan-b-napacha» s c b ∧ ¬correction «rabbi-yochanan-b-napacha» b (¬c) s) := by
  refine ⟨by decide, ?_⟩
  unfold correction at *
  grind

end Talmud.ResidualOwnership
