import VerifiedTalmud.Catalog
/-! 18b:17. When the rooster put its head into the vessel’s airspace; the flags mark a rooster and its head inside. Half the damage; the damage is modeled as an even amount. -/
namespace Talmud.RoosterCrowingIntoGlass
open Catalog

def words : List String := ["תא", "שמע", "דתני", "רמי", "בר", "יחזקאל", "תרנגול", "שהושיט", "ראשו", "לאויר", "כלי", "זכוכית", "ותקע", "בו", "ושברו", "משלם", "נזק", "שלם", "ואמר", "רב", "יוסף", "אמרי", "בי", "רב", "סוס", "שצנף", "וחמור", "שנער", "ושיבר", "את", "הכלים", "משלם", "חצי", "נזק"]

abbrev fullDamage (rooster headInside : Bool) := rooster && headInside
abbrev horsePays (damage : Nat) : Nat := damage / 2

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 3).take 3 = ["רמי", "בר", "יחזקאל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 3 = ["יוסף", "אמרי", "בי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 6 = ["תרנגול", "שהושיט", "ראשו", "לאויר", "כלי", "זכוכית"]) ∧
    (fullDamage true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Nat) :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 4 = ["סוס", "שצנף", "וחמור", "שנער"]) ∧
    (horsePays (2 * d) = d) := by
  refine ⟨by decide, ?_⟩
  unfold horsePays
  omega

end Talmud.RoosterCrowingIntoGlass
