import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VillageMyriadsReading
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:20.
MODELING: Use Johanan’s Hebrew sixty myriads, contrasting English 60,000. Treat the smallest village as a lower bound only, with no estimate of historical population. -/

def report (p : Person) (myriads : Nat) (villages : Nat) := p=«rabbi-yochanan-b-napacha» ∧ myriads=60 ∧ villages=10000*myriads

def scale (villages : Nat) (smallest : Nat) (total : Nat) := total≥villages*smallest

def attribution20 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "מִגִּבְתְּ", "וְעַד", "אַנְטִיפַּרִיס", "שִׁשִּׁים", "רִיבּוֹא", "עַיָירוֹת", "הָיוּ.", "הַקְטַנָּה", "שֶׁבָּהֶן", "הִיא", "הָיְתָה", "בֵית", "שֶׁמֶשׁ.", "דִּכְתִיב", "בָּהּ", "וַיַּךְ", "בְּאַנְשֵׁי", "בֵית", "שֶׁמֶשׁ", "כִּי", "רָאוּ", "בַּאֲרוֹן", "יי", "וגו׳.", "וְאֵילּוּ", "מֵרוּחַ", "אַחַת", "הָיוּ.", "אִין", "אַתְּ", "מְבַצֵּעַ", "לָהּ", "קָנֵיי", "לָא", "נְסַיָיה.", "אָמַר", "רִבִּי", "חֲנִינָה.", "קָפְצָה", "לָהּ", "אֶרֶץ", "יִשְׂרָאֵל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution20.drop 39).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  false

theorem decimalDifference (myriads : Nat) (villages : Nat) : (participant «rabbi-chanina-b-chama» = true) ∧
    (report «rabbi-yochanan-b-napacha» myriads villages → villages=10*60000) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

theorem aggregateLowerBound (myriads : Nat) (villages : Nat) (smallest : Nat) (total : Nat) : (participant «rabbi-chanina-b-chama» = true) ∧
    (report «rabbi-yochanan-b-napacha» myriads villages → scale villages smallest total → total≥600000*smallest) := by
  refine ⟨by decide, ?_⟩
  unfold report scale
  rintro ⟨_,h,v⟩
  rw [v,h]
  simp

end Talmud.VillageMyriadsReading
