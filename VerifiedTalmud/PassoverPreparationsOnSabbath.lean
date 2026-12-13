import VerifiedTalmud.Catalog
/-! 6:1:1. In a classification by principal rite and the final group of preparations, Rabbi Eliezer changes the decision only for the latter group. Roasting and rinsing are outside both affirmative groups, so changing the view about preparations leaves their exclusion in place. -/
namespace Talmud.PassoverPreparationsOnSabbath
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "דְבָרִים", "בַּפֶּסַח", "דּוֹחִין", "אֶת", "הַשַּׁבָּת", "שְׁחִיטָתוֹ", "וּזְרִיקַת", "דָּמוֹ", "וּמִיחוּי", "קְרָבָיו", "וְהֶקְטֵר", "חֲלָבָיו.", "אֲבָל", "צְלִיָיתוֹ", "וַהֲדָחַת", "קְרָבָיו", "אֵינָן", "דּוֹחִין.", "הַרְכָּבוֹ", "וַהֲבָאָתוֹ", "מִחוּץ", "לַתְּחוּם", "וַחֲתִיכַת", "יַבַּלְתּוֹ", "אֵינָן", "דּוֹחִין.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "דּוֹחִין:"]

def overrides (eliez rite prep : Bool) := rite || (eliez && prep)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 12 = ["הַרְכָּבוֹ", "וַהֲבָאָתוֹ", "מִחוּץ", "לַתְּחוּם", "וַחֲתִיכַת", "יַבַּלְתּוֹ", "אֵינָן", "דּוֹחִין.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "דּוֹחִין:"]) ∧
    (overrides true r p ≠ overrides false r p ↔ r = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 6 = ["אֲבָל", "צְלִיָיתוֹ", "וַהֲדָחַת", "קְרָבָיו", "אֵינָן", "דּוֹחִין."]) ∧
    (overrides e false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PassoverPreparationsOnSabbath
