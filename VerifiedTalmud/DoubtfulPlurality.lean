import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulPlurality
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:7:8.
MODELING: Use Zeira’s report and following clarification on when doubt requires a plurality. Do not infer automatic permission from the loss of that requirement. -/

def needs (p : Person) (count : Nat) := p=«rav-zera» ∧ count≤50

def attribution8 : List String := ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "פְדָיָה", "תְּרוּמָה", "אוֹסֶרֶת", "בְּוַודַּיָיהּ", "בְּמֵאָה", "וּסְפֵיקָהּ", "בַּחֲמִשִּׁים.", "הָא", "שִׁשִּׁים", "לֹא", "שִׁבְעִים", "לֹא", "עַד", "חֲמִשִּׁים", "צְרִיכָה", "רוֹב", "מִיכָּן", "וָאֵילַךְ", "אֵינָהּ", "צְרִיכָה", "רוֹב."]

def participant (p : Person) : Bool :=
  if p = «rebbi-pedaiah» then decide ((attribution8.drop 3).take 2 = ["רִבִּי", "פְדָיָה"]) else
  false

theorem boundary (count : Nat) : (participant «rebbi-pedaiah» = true) ∧
    (needs «rav-zera» count ∧ ¬needs «rav-zera» (count+1) ↔ count=50) := by
  refine ⟨by decide, ?_⟩
  unfold needs at *
  grind

theorem furtherAdditions (count : Nat) (extra : Nat) : (participant «rebbi-pedaiah» = true) ∧
    (needs «rav-zera» count → (¬needs «rav-zera» (count+extra) ↔ 50-count<extra)) := by
  refine ⟨by decide, ?_⟩
  unfold needs at *
  grind

end Talmud.DoubtfulPlurality
