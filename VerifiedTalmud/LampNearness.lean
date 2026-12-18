import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LampNearness
open Catalog
set_option autoImplicit false

def practice (p : Person) (n r : Prop) := p=«rav-zera» ∧ ((r → n))

def attribution12 : List String := ["תַּנִּי", "רִבִּי", "אוֹשַׁעְיָא", "אֲפִילוּ", "טְרִקְלִין", "עֶשֶׂר", "עַל", "עֶשֶׂר", "מְבָרְכִין.", "רִבִּי", "זְעִירָא", "מַקְרִיב", "קוֹמֵיהּ", "בּוּצִינָא.", "אָמְרִין", "לֵיהּ", "תַלְמִידָיו", "רִבִּי", "מַה", "אַתְּ", "מַחְמִיר", "עָלֵינוּ.", "וְהָתַנִּי", "רִבִּי", "אוֹשַׁעְיָא", "אֲפִילוּ", "טְרִקְלִין", "עֶשֶׂר", "עַל", "עֶשֶׂר", "מְבָרְכִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution12.drop 0).take 3 = ["תַּנִּי", "רִבִּי", "אוֹשַׁעְיָא"]) else
  false

theorem limit (r : Prop) : (participant «rabbi-oshaya» = true) ∧
    ((practice «rav-zera» True r ∧ ¬practice «rav-zera» False r) ↔ r) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

theorem observation (n : Prop) : (participant «rabbi-oshaya» = true) ∧
    ((practice «rav-zera» n True ∧ practice «rav-zera» n False) ↔ n) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

end Talmud.LampNearness
