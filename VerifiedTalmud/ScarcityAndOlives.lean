import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ScarcityAndOlives
open Catalog

/- SOURCE: Jerusalem Talmud Peah 7:1:6–7.
MODELING: Compare Yose's olive exclusion as a blanket reading and as temporally restricted by the report about scarcity. Hold other exceptions outside the domain, with marked trees excluded for this comparison. -/

def blanket (p : Person) (marked : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬marked

def limited (scarce : Prop) (marked : Prop) := scarce ∧ ¬marked

def attribution6 : List String := ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "אֵין", "שִׁכְחָה", "לְזֵיתִים.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים", "לֹא", "אָמַר", "רִבִּי", "יוֹסֵי", "אֶלָּא", "בָרִאשׁוֹנָה", "שֶׁלֹּא", "הָיוּ", "הַזֵּתִים", "מְצוּיִן", "שֶׁבָּא", "אַדְרִיָינוּס", "הָרָשָׁע", "וְהֶחֱרִיב", "אֶת", "כָּל", "הָאָרֶץ.", "אֲבָל", "עַכְשָׁיו", "שֶׁהַזֵּתִים", "מְצוּיִין", "יֵשׁ", "לָהֶן", "שִׁכְחָה."]
def attribution7 : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "לֹא", "חִיֵיב", "אָדָם", "שִׁכְחָה", "לְזֵתִים", "אֶלָּא", "רִבִי", "עֲקִיבָה", "דּוּ", "דָּרַשׁ", "אַחֲרֶיךָ", "אַחֲרֶיךָ.", "מֵעַתָּה", "אֵין", "שִׁכְחָה", "לְזֵתִים", "כְּרִבִי", "יוֹסֵי", "דְּלֹא", "דָּרַשׁ", "אַחֲרֶיךָ.", "הָתִיבוּן", "הֲרֵי", "עוֹמֶר", "שִׁכְחָה", "הֲרֵי", "לֹא", "כְתִיב", "אַחֲרֶיךָ.", "מִּכֵּיוָן", "שֶׁכְּתִיב", "לֹא", "תָשׁוּב", "לְקַחְתּוֹ", "כְּמִי", "שֶׁכְּתִיב", "אַחֲרֶיךָ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-simeon-b-yaqim» then decide ((attribution6.drop 7).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יָקִים"]) else
  if p = «hadrian» then decide ((attribution6.drop 22).take 1 = ["אַדְרִיָינוּס"]) else
  if p = «rabbi-akiva» then decide ((attribution7.drop 8).take 3 = ["אֶלָּא", "רִבִי", "עֲקִיבָה"]) else
  false

theorem scopeOfChange (scarce : Prop) (marked : Prop) : (participant «rebbi-simeon-b-yaqim» = true ∧
     participant «hadrian» = true ∧
     participant «rabbi-akiva» = true) ∧
    (blanket «rabbi-yose-b-chalafta» marked ∧ ¬limited scarce marked ↔ ¬marked ∧ ¬scarce) := by
  refine ⟨by decide, ?_⟩
  unfold blanket limited at *
  grind

theorem timeDependence (marked : Prop) : (participant «rebbi-simeon-b-yaqim» = true ∧
     participant «hadrian» = true ∧
     participant «rabbi-akiva» = true) ∧
    (¬(limited True marked ↔ limited False marked) ↔ blanket «rabbi-yose-b-chalafta» marked) := by
  refine ⟨by decide, ?_⟩
  unfold blanket limited at *
  grind

end Talmud.ScarcityAndOlives
