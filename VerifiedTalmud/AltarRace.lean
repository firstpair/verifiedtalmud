import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AltarRace
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:1:14.
MODELING: Hiyya’s four-cubit rule as reported. First and second are times entering the altar zone. Approach times refer to a separate earlier ramp mark. Leave ties undecided. -/

def winner (p : Person) (first : Nat) (second : Nat) := p=«rabbi-chiyya» ∧ first<second

def early (approachA : Nat) (approachB : Nat) := approachA<approachB

def attribution14 : List String := ["מַה", "בֵין", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת", "לַכֶּבֶשׁ", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת", "לַמִּזְבֵּחַ.", "מִן", "מַה", "דְתַנִּינָן.", "מַעֲשֶׂה", "שֶׁהָיוּ", "שְׁנַיִם", "שָׁוִין", "רָצִין", "וְעוֹלִין", "בַּכֶּבֶשׁ.", "הָדָא", "אָמְרָה.", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת", "לַמִּזְבֵּחַ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "בְּפֵירוּשׁ", "תַּנִּי", "לָהּ", "רִבִּי", "חִיָיה.", "כָּל", "הַקּוֹדֵם", "אֶת", "חֲבֵירוֹ", "לְתוֹךְ", "אַרְבַּע", "אַמּוֹת", "[לַמִּזְבֵּחַ]", "זָכָה."]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution14.drop 27).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem overtaking (first : Nat) (second : Nat) (approachA : Nat) (approachB : Nat) : (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (early approachA approachB → first≠second → (¬winner «rabbi-chiyya» first second ↔ second<first)) := by
  refine ⟨by decide, ?_⟩
  unfold winner early at *
  grind

theorem equalTravel (first : Nat) (second : Nat) (approachA : Nat) (approachB : Nat) (span : Nat) : (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (first=approachA+span → second=approachB+span → (winner «rabbi-chiyya» first second ↔ early approachA approachB)) := by
  refine ⟨by decide, ?_⟩
  unfold winner early at *
  grind

end Talmud.AltarRace
