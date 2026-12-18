import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RetainedHold
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:1:14.
MODELING: The qualification attributed to Yohanan ben Marius. Read it here as restricting the proposed permission. No identification with other sages named Yohanan. -/

def ordinary (coals : Prop) := coals

def qualified (coals : Prop) (held : Prop) := coals ∧ held

def attribution14 : List String := ["תָּלוּי", "בְיָתֵד", "וּנְתָנוֹ", "עַל", "גַּבֵּי", "סַפְסָל.", "נֹאמַר.", "אִם", "הָיָה", "מְפוּחָם", "מוּתָּר.", "וְאִם", "לָאו", "אָסוּר.", "אָמַר", "רִבִּי", "יוֹחָנָן", "בֵּרִבִּי", "מַרְיָיה.", "בְּשֶׁלֹּא", "הֶעֱבִיר", "אֶת", "יָדוֹ", "מִמֶּנּוּ.", "אֲבָל", "אִם", "הֶעֱבִיר", "אֶת", "יָדוֹ", "מִמֶּנּוּ", "אָסוּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-marya» then decide ((attribution14.drop 15).take 4 = ["רִבִּי", "יוֹחָנָן", "בֵּרִבִּי", "מַרְיָיה."]) else
  false

theorem releaseGap (coals : Prop) (held : Prop) : (participant «rabbi-yohanan-b-marya» = true) ∧
    (ordinary coals ∧ ¬qualified coals held ↔ coals ∧ ¬held) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary qualified at *
  grind

theorem independentConditions (coals : Prop) (held : Prop) : (participant «rabbi-yohanan-b-marya» = true) ∧
    (¬qualified False held ∧ (qualified coals True ↔ ordinary coals)) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary qualified at *
  grind

end Talmud.RetainedHold
