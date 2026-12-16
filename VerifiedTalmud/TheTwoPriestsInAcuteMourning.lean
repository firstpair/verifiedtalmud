import VerifiedTalmud.Catalog
/-! 3:3:1. Use the first coordinate for tearing below, the second for performing the service while mourning and the third for eating. Tearing below and performing the service coincide in this comparison. Neither priest eats. The High Priest alone supplies a case in which performing the service and eating have different statuses. -/
namespace Talmud.TheTwoPriestsInAcuteMourning
open Catalog

def words : List String := ["משנה:", "כֹּהֵן", "גָדוֹל", "פּוֹרֵם", "מִלְּמַטָּן", "וְהַהֶדְיוֹט", "מִלְמַעְלָן.", "כֹּהֵן", "גָּדוֹל", "מַקְרִיב", "אוֹנֵן", "וְלֹא", "אוֹכֵל", "וְהַהֶדְיוֹט", "לֹא", "מַקְרִיב", "וְלֹא", "אוֹכֵל:"]

abbrev practice1063 (high : Bool) := (high,high,false)

theorem textualCase (h : Bool) :
    ((words.drop 1).take 6 = ["כֹּהֵן", "גָדוֹל", "פּוֹרֵם", "מִלְּמַטָּן", "וְהַהֶדְיוֹט", "מִלְמַעְלָן."]) ∧
    ((practice1063 h).1 = (practice1063 h).2.1 ∧ (practice1063 h).1 = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 7).take 11 = ["כֹּהֵן", "גָּדוֹל", "מַקְרִיב", "אוֹנֵן", "וְלֹא", "אוֹכֵל", "וְהַהֶדְיוֹט", "לֹא", "מַקְרִיב", "וְלֹא", "אוֹכֵל:"]) ∧
    ((practice1063 h).2.1 ≠ (practice1063 h).2.2 ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheTwoPriestsInAcuteMourning
