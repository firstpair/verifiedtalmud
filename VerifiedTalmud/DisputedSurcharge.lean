import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DisputedSurcharge
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:2:4.
MODELING: Test the proposed limitation of Joshua's exemption to the surcharge against the full exemption reading. -/

def full (p : Person) (principal : Prop) (fifth : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ¬principal ∧ ¬fifth

def limited (p : Person) (principal : Prop) (fifth : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ principal ∧ ¬fifth

def attribution4 : List String := ["וְהָתַנִּינָן", "רִבִּי", "לִיעֶזֶר", "מְחַיֵיב", "קֶרֶן", "וְחוֹמֶשׁ.", "וְרִבִּי", "יוֹשׁוּעַ", "פּוֹטֵר.", "הֲווֹן", "בָּעֵיי", "מֵימַר", "מַה", "פְלִיגִין", "בְּחוֹמֶשׁ", "אֲבָל", "בְּקֶרֶן", "אֲפִילוּ", "רִבִּי", "יוֹשׁוּעַ", "מוֹדֵי.", "מַה", "פְלִיגִין", "לְשֶׁעָבַר", "אֲבָל", "לָבֹא", "אֲפִילוּ", "רִבִּי", "יוֹשׁוּעַ", "מוֹדֵי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution4.drop 1).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  false

theorem whatTheAccountsShare (principal : Prop) (fifth : Prop) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (full «rabbi-yehoshua-b-hananyah» principal fifth ∨ limited «rabbi-yehoshua-b-hananyah» principal fifth ↔ ¬fifth) := by
  refine ⟨by decide, ?_⟩
  unfold full limited at *
  grind

theorem againstEliezer (principal : Prop) (fifth : Prop) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (principal → ¬full «rabbi-yehoshua-b-hananyah» principal fifth ∧ (¬limited «rabbi-yehoshua-b-hananyah» principal fifth ↔ fifth)) := by
  refine ⟨by decide, ?_⟩
  unfold full limited at *
  grind

end Talmud.DisputedSurcharge
