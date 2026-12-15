import VerifiedTalmud.Catalog
/-! 7:7:3. Day indices express only relative timing. Retain only the weak lower bound of plurality from many. Increasing any compatible count preserves that bound and the date. -/
namespace Talmud.HaninaDatesTheLosses
open Catalog

def words : List String := ["תַּנֵּי.", "רִבִּי", "חֲנִינָה", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "הַרְבֶּה", "חֲלָלִים", "נָפְלוּ", "בְּאוֹתוֹ", "הַיּוֹם", "שֶׁהֶחֱנִיפוּ", "לוֹ."]

abbrev fits (flattery deaths count : Nat) := flattery = deaths ∧ 1 < count

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 1).take 4 = ["רִבִּי", "חֲנִינָה", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (k d n : Nat) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 9).take 4 = ["בְּאוֹתוֹ", "הַיּוֹם", "שֶׁהֶחֱנִיפוּ", "לוֹ."]) ∧
    (0 < k → ¬ fits d (d+k) n) := by
  refine ⟨by decide, ?_⟩
  unfold fits; omega

theorem consequence (d e n : Nat) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 6).take 3 = ["הַרְבֶּה", "חֲלָלִים", "נָפְלוּ"]) ∧
    (fits d e n → fits d e (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold fits; omega

end Talmud.HaninaDatesTheLosses
