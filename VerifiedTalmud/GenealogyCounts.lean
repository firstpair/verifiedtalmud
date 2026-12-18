import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GenealogyCounts
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:8.
MODELING: Represent only the three quoted counts of classes, leaving the resolution of the uncertain status cases to the text. Intermediate refers to the joint count of Gamliel and Eliezer. -/

def classes (p : Person) (base : Nat) (intermediate : Nat) (full : Nat) := p=«rabban-gamliel» ∧ base=8 ∧ intermediate=9 ∧ full=10

def attribution8 : List String := ["תַּמָּן", "תַּנִּינָן", "סָפֵק", "בֶּן", "תֵּשַׁע", "לָרִאשׁוֹן", "בֶּן", "שִׁבְעָה", "לָאַחֲרוֹן.", "יוֹצִיא", "וְהַוְולָד", "כָּשֵׁר", "וְחַיָיבִין", "אָשָׁם", "תָּלוּי.", "תַּנֵּי.", "הָרִאשׁוֹן", "כָּשֵׁר", "לִהְיוֹת", "כֹּהֵן", "גָּדוֹל", "וְהַשֵּׁינִי", "מַמְזֵר", "בְּסָפֵק.", "רִבִּי", "אֱלִעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "אֵין", "מַמְזֵר", "בְּסָפֵק.", "מוֹדֶה", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "בִּסְפֵק", "כּוּתִים", "וּבִסְפֵק", "חַלָּלִים.", "כְּהַהִיא", "דְתַנִּינָן", "תַּמָּן.", "עשָׂרָה", "יוּחֲסִין", "עָלוּ", "מִבָּבֶל.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "שְׁמוֹנֶה.", "עַל", "דַּעְתִּין", "דְּרַבָּן", "גַּמְלִיאֵל", "וְרִבִּי", "לִיעֶזֶר", "תִּשְׁעָה.", "עַל", "דַּעְתִּין", "דְּרַבָּנִן", "עֲשָׂרָה."]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-genealogies» then decide ((attribution8.drop 50).take 4 = ["דְּרִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution8.drop 59).take 3 = ["וְרִבִּי", "לִיעֶזֶר", "תִּשְׁעָה."]) else
  false

theorem middleCount (base : Nat) (intermediate : Nat) (full : Nat) : (participant «eliezer-ben-yaakov-genealogies» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (classes «rabban-gamliel» base intermediate full → 2*intermediate=base+full ∧ base<intermediate ∧ intermediate<full) := by
  refine ⟨by decide, ?_⟩
  unfold classes at *
  grind

theorem uniqueAdjustment (base : Nat) (intermediate full step : Nat) : (participant «eliezer-ben-yaakov-genealogies» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (classes «rabban-gamliel» base intermediate full → (base+step=intermediate ∧ intermediate+step=full ↔ step=1)) := by
  refine ⟨by decide, ?_⟩
  unfold classes at *
  grind

end Talmud.GenealogyCounts
