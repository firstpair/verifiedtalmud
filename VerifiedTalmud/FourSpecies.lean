import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FourSpecies
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:2.
MODELING: Ishmael son of Yose lists four kinds for the halter in his father's name. Count the kinds represented once each and group horse with mule and camel with donkey. -/

def fourSpecies (p : Person) (firstPair : Nat) (lastPair : Nat) (count : Nat) := p=«rabbi-yishmael-b-yose» ∧ (firstPair≤2 ∧ lastPair≤2 ∧ count=firstPair+lastPair)

def attribution2 : List String := ["הלכה:", "בַּמֶּה", "בְּהֵמָה", "יוֹצְאָה", "וּבַמָּה", "אֵינָהּ", "יוֹצְאָה", "כול׳.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוּסֵי", "מִשּׁוּם", "אָבִיו.", "אַרְבַּע", "בְּהֵמוֹת", "נִמְשָׁכוֹת", "בָּאִיפְסָר", "וְאֵילּוּ", "הֵן.", "הַסּוּס", "וְהַפֶּרֶד", "הַגָּמָל", "וְהַחֲמוֹר.", "אָמַר", "רִבִּי", "חִזְקִיָּה.", "וְסִימָנָא", "וְכֵן", "תִּהְיֶה", "מַגֵּפַת", "הַסּוּס", "הַפֶּרֶד", "הַגָּמָל", "וְהַחֲמוֹר.", "רַב", "אָמַר.", "הֲלָכָה", "כְּרִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוּסֵי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution2.drop 13).take 2 = ["מִשּׁוּם", "אָבִיו."]) else
  if p = «rabbi-hizkiyah» then decide ((attribution2.drop 26).take 2 = ["רִבִּי", "חִזְקִיָּה."]) else
  if p = «zechariah» then decide ((attribution2.drop 29).take 4 = ["וְכֵן", "תִּהְיֶה", "מַגֵּפַת", "הַסּוּס"]) else
  if p = «rav» then decide ((attribution2.drop 36).take 2 = ["רַב", "אָמַר."]) else
  false

theorem criterion (firstPair : Nat) (lastPair : Nat) (count : Nat) (h : fourSpecies «rabbi-yishmael-b-yose» firstPair lastPair count) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «zechariah» = true ∧
     participant «rav» = true) ∧
    (count=4 ↔ firstPair=2 ∧ lastPair=2) := by
  refine ⟨by decide, ?_⟩
  unfold fourSpecies at *
  grind

theorem consequence (firstPair : Nat) (lastPair : Nat) (count : Nat) (h : fourSpecies «rabbi-yishmael-b-yose» firstPair lastPair count) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «zechariah» = true ∧
     participant «rav» = true) ∧
    (count=3 ↔ (firstPair=1 ∧ lastPair=2) ∨ (firstPair=2 ∧ lastPair=1)) := by
  refine ⟨by decide, ?_⟩
  unfold fourSpecies at *
  grind

end Talmud.FourSpecies
