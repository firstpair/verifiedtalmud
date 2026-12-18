import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:6:7. Rabbi Elazar transmits the argument selecting a use allowed for the living but denied for the dead.
MODEL: Compare only the proposed alternatives. Eligibility for the living is indispensable before the contrast can operate.
-/
namespace Talmud.AnointingElimination
open Catalog

def test (v : Person) (l d : Prop) := v=«rabbi-elazar-b-pedat» ∧ (l ∧ ¬d)

def attribution7 : List String := ["מְנַיִין", "שֶׁהוּא", "מְחוּוָּר", "בַּעֲשֵׂה.", "רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "סִימַיי.", "וְלֹא", "נָתַתִּי", "מִמֶּנּוּ", "לְמֵת.", "מָה", "נָן", "קַיָימִין.", "אִם", "לְהָבִיא", "לֹו", "אָרוֹן", "וְתַכְרִיכִין.", "דָּבָר", "שֶׁהוּא", "מוּתָּר", "לַחַי.", "לַחַי", "הוּא", "אָסוּר.", "לֹא", "כָל", "שֶׁכֵּן", "לָמֵת.", "אֵי", "זֶהוּ", "דָבָר", "שֶׁהוּא", "מוּתָּר", "לַחַי", "וְאָסוּר", "לָמֵת.", "הֲוֵי", "אוֹמֵר.", "זוֹ", "סִיכָה."]

def participant (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((attribution7.drop 7).take 2 = ["רִבִּי", "סִימַיי."]) else
  false

theorem criterion (l d : Prop) :
    (participant «rebbi-simai» = true) ∧
    (¬test «rabbi-elazar-b-pedat» l d ∧ ¬test «rabbi-elazar-b-pedat» d l ↔ (l ↔ d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l d : Prop) :
    (participant «rebbi-simai» = true) ∧
    (test «rabbi-elazar-b-pedat» l False ∧ ¬test «rabbi-elazar-b-pedat» l d ↔ l ∧ d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.AnointingElimination
