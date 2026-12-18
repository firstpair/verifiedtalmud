import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReturnedResidue
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:9.
MODELING: Justus’s objection relies on comparability with recoverable residue. Use the reply that fire removes edibility as a relevant difference. -/

def analogy (p : Person) (tilted : Prop) (edible : Prop) := p=«rebbi-justus-b-shunem» ∧ tilted ∧ edible

def reply (edible : Prop) (fire : Prop) := fire → ¬edible

def attribution9 : List String := ["רִבִּי", "יוּסְטֵי", "בַּר", "שׁוּנֶם", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "תַּנִּינָן", "אִם", "הִרְכִּינָהּ", "וּמִיצֵּת", "הֲרֵי", "זוֹ", "תְרוּמָה", "וְאַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "לֵיהּ", "כָּאן", "עַל", "יְדֵי", "הָאוֹר", "נִגְעָל", "וְיוֹצֵא."]

def participant (p : Person) : Bool :=
  if p = «mana-heated-vessel» then decide ((attribution9.drop 6).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem excludedComparison (tilted : Prop) (edible : Prop) (fire : Prop) : (participant «mana-heated-vessel» = true) ∧
    (reply edible fire → fire → ¬analogy «rebbi-justus-b-shunem» tilted edible) := by
  refine ⟨by decide, ?_⟩
  unfold analogy reply at *
  grind

theorem missingPremise (tilted : Prop) (edible : Prop) (fire : Prop) : (participant «mana-heated-vessel» = true) ∧
    (reply edible fire → analogy «rebbi-justus-b-shunem» tilted edible → ¬fire) := by
  refine ⟨by decide, ?_⟩
  unfold analogy reply at *
  grind

end Talmud.ReturnedResidue
