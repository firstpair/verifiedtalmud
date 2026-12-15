import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:7. Through a partition of people who did not know they served as one. The first flag says the people formed a wall, the second that they were unaware. Levi is the Amora levi-b-sisi. Straw for Levi, fodder for Zeʼeiri and water for Rav Shimi bar Ḥiyya: one each, three in all. -/
namespace Talmud.StrawFodderAndWater
open Catalog

def words : List String := ["לוי", "אעילו", "ליה", "תיבנא", "זעירי", "אספסתא", "רב", "שימי", "בר", "חייא", "מיא:"]

abbrev broughtThrough (humanWall unaware : Bool) : Bool := humanWall && unaware
abbrev deliveries (straw fodder water : Nat) : Nat := straw + fodder + water

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 2 = ["לוי", "אעילו"]) else
  if p = «zeiri» then decide ((words.drop 4).take 2 = ["זעירי", "אספסתא"]) else
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 6).take 4 = ["רב", "שימי", "בר", "חייא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 0).take 4 = ["לוי", "אעילו", "ליה", "תיבנא"]) ∧
    (broughtThrough true true = true ∧ broughtThrough h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s f w : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 4).take 6 = ["זעירי", "אספסתא", "רב", "שימי", "בר", "חייא"]) ∧
    (s = 1 → f = 1 → w = 1 → deliveries s f w = 3) := by
  refine ⟨by decide, ?_⟩
  unfold deliveries
  omega

end Talmud.StrawFodderAndWater
