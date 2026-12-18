import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PalmFuelHistory
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:1:6.
MODELING: Assi’s two dry fuel categories distinguished by whether the palm material was previously moist. The short title Rabbi Assi uses the index’s second Asi key without an independent biographical identification. -/

def wood (p : Person) (dry : Prop) (wasWet : Prop) := p=«rabbi-assi» ∧ dry ∧ wasWet

def straw (dry : Prop) (wasWet : Prop) := dry ∧ ¬wasWet

def attribution6 : List String := ["דָּנִיֵּאל", "בְּרֵיהּ", "דְּרִבִּי", "קָטִינָא", "בְשֵׁם", "רִבִּי", "אַסִּי.", "שִׁיזְרֵי", "חֳרִיּוֹת", "כְּגֶפֶת", "וּכְעֵצִים.", "הָדָא", "דְתֵימַר", "כְּשֶׁהָיוּ", "לַחִין", "וְיָבְשׁוּ.", "אֲבָל", "אִם", "הָיוּ", "יְבֵישִׁין", "מִתְּחִילָּתָן", "כְּקַשׁ", "וְכִגְבָבָה", "הֵן."]

def participant (p : Person) : Bool :=
  if p = «rebbi-daniel-b-rav-qatina» then decide ((attribution6.drop 0).take 4 = ["דָּנִיֵּאל", "בְּרֵיהּ", "דְּרִבִּי", "קָטִינָא"]) else
  false

theorem exhaustion (dry : Prop) (wasWet : Prop) : (participant «rebbi-daniel-b-rav-qatina» = true) ∧
    (dry ↔ (wood «rabbi-assi» dry wasWet ∨ straw dry wasWet) ∧ ¬(wood «rabbi-assi» dry wasWet ∧ straw dry wasWet)) := by
  refine ⟨by decide, ?_⟩
  unfold wood straw at *
  grind

theorem historyMatters (dry : Prop) (wasWet : Prop) : (participant «rebbi-daniel-b-rav-qatina» = true) ∧
    (dry → (wood «rabbi-assi» dry wasWet ↔ ¬straw dry wasWet)) := by
  refine ⟨by decide, ?_⟩
  unfold wood straw at *
  grind

end Talmud.PalmFuelHistory
