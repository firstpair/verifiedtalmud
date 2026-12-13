import VerifiedTalmud.Catalog
/-! 7:5:10. The praised pairings in the two reports about Grace after Meals. Approval here means attestation in this paragraph only. -/
namespace Talmud.ThanksgivingPlacements
open Catalog

def words : List String := ["רִבִּי", "זְרִיקָן", "בַּר", "חָמוֹי", "דְּרִבִּי", "זְרִיקָן", "הִזְכִּיר", "שֶׁל", "חֲנוּכָּה", "בָּאָרֶץ", "וְקִילְּסוּ", "אוֹתוֹ.", "רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיא", "בַּר", "בָּא", "הִזְכִּיר", "דַּיָין", "אֱמֶת", "בְּהַטּוֹב", "וּמֵטִיב", "וְקִלְּסוּ", "אוֹתוֹ."]

inductive Addition where | hanukkah | trueJudge deriving DecidableEq
inductive Blessing where | land | good deriving DecidableEq
def place : Addition → Blessing
  | .hanukkah => .land
  | .trueJudge => .good

def inPassage (p : Person) : Bool :=
  if p = «rebbi-zeriqan-b-the-father-in-law-of-rebbi-zeriqan» then decide ((words.drop 0).take 6 = ["רִבִּי", "זְרִיקָן", "בַּר", "חָמוֹי", "דְּרִבִּי", "זְרִיקָן"]) else
  false

theorem distinguish (a b : Addition) :
    (inPassage «rebbi-zeriqan-b-the-father-in-law-of-rebbi-zeriqan» = true ∧
     (words.drop 6).take 6 = ["הִזְכִּיר", "שֶׁל", "חֲנוּכָּה", "בָּאָרֶץ", "וְקִילְּסוּ", "אוֹתוֹ."] ∧
     (words.drop 19).take 7 = ["הִזְכִּיר", "דַּיָין", "אֱמֶת", "בְּהַטּוֹב", "וּמֵטִיב", "וְקִלְּסוּ", "אוֹתוֹ."]) ∧
    (place a = place b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem unique (b : Blessing) :
    (inPassage «rebbi-zeriqan-b-the-father-in-law-of-rebbi-zeriqan» = true ∧
     (words.drop 7).take 3 = ["שֶׁל", "חֲנוּכָּה", "בָּאָרֶץ"] ∧
     (words.drop 20).take 4 = ["דַּיָין", "אֱמֶת", "בְּהַטּוֹב", "וּמֵטִיב"]) ∧
    (∃ a, place a = b ∧ ∀ c, place c = b → c = a) := by
  refine ⟨by decide, ?_⟩
  cases b with
  | land => exact ⟨.hanukkah, rfl, by intro c; cases c <;> simp [place]⟩
  | good => exact ⟨.trueJudge, rfl, by intro c; cases c <;> simp [place]⟩

end Talmud.ThanksgivingPlacements
