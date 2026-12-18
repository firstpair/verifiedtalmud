import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrustAboard
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:4.
MODELING: On a single inward crossing, assume crust and entry are distinct times and the ship remains inside after entry. Apply Akiva's assignment to the place where the crust forms. -/

def liable (p : Person) (entry : Nat) (crust : Nat) := p=Person.akiva ∧ entry<crust

def attribution4 : List String := ["מָה", "מְקַיֵים", "רִבִּי", "עֲקִיבָה", "טַעֲמָא", "דְּרִבִּי", "לִיעֶזֶר", "לֶחֶם", "הָאָרֶץ.", "בִּסְפִינָה", "שֶׁנִּכְנְסָה", "לָאָרֶץ.", "אִם", "קִירְמוּ", "פָנֶיהָ", "מִן", "הַחוּט", "וְלִפְנִים", "חַיֶיבֶת.", "מִן", "הַחוּט", "וְלַחוּץ", "פְּטוּרָה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "עֵקִיבָה", "הִיא", "סְפִינְתָא", "הִיא", "עִיסַּת", "הַגּוֹי", "הִיא", "הַכְנָסָתָן", "שֶׁהַכֹּל", "הוֹלֵךְ", "אַחַר", "קְרִימָה", "בַתַּנּוּר.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "עֲקִיבָה", "בְּהַכְנָסָתָן", "לָאָרֶץ", "שֶׁהַכֹּל", "הוֹלֵךְ", "אַחַר", "קְרִימָה", "בַּתַּנּוּר.", "מִן", "מָה", "דְּרִבִּי", "עֲקִיבָה", "מָתִיב", "לְרִבִּי", "לִיעֶזֶר", "וְהוּא", "מְקַבֵּל", "מִינֵּיהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution4.drop 5).take 2 = ["דְּרִבִּי", "לִיעֶזֶר"]) else
  false

theorem outsideCase (entry : Nat) (crust : Nat) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (entry≠crust → (¬liable Person.akiva entry crust ↔ crust<entry)) := by
  refine ⟨by decide, ?_⟩
  unfold liable at *
  grind

theorem effectOfADelay (delay : Nat) (entry crust : Nat) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (liable Person.akiva entry crust → (crust<entry+delay ↔ crust-entry<delay)) := by
  refine ⟨by decide, ?_⟩
  unfold liable at *
  grind

end Talmud.CrustAboard
