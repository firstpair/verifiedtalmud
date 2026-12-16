import VerifiedTalmud.Catalog
/-! 44a:4. Index reaches by natural numbers. Any witnesses to growth and its absence must designate different reaches. Given the two local observations, neither universal growth nor universal barrenness follows for the Kidron. -/
namespace Talmud.DifferentReachesOfTheKidron
open Catalog

def words : List String := ["ולא", "והתניא", "אלו", "ואלו", "מתערבין", "באמה", "ויוצאין", "לנחל", "קדרון", "ונמכרין", "לגננין", "לזבל", "ומועלין", "בהן", "מקומות", "מקומות", "יש", "בו", "יש", "מקום", "מגדל", "צמחין", "ויש", "מקום", "שאין", "מגדל", "צמחין"]

abbrev varied160 (grows : Nat → Prop) := (∃ a, grows a) ∧ (∃ b, ¬ grows b)

theorem textualCase (g : Nat → Prop) :
    ((words.drop 14).take 13 = ["מקומות", "מקומות", "יש", "בו", "יש", "מקום", "מגדל", "צמחין", "ויש", "מקום", "שאין", "מגדל", "צמחין"]) ∧
    (varied160 g → ∃ a b, a ≠ b ∧ g a ∧ ¬ g b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨a, b, fun h => hb (h ▸ ha), ha, hb⟩

theorem consequence (g : Nat → Prop) :
    ((words.drop 9).take 3 = ["ונמכרין", "לגננין", "לזבל"] ∧
     (words.drop 22).take 5 = ["ויש", "מקום", "שאין", "מגדל", "צמחין"]) ∧
    (varied160 g → ¬ (∀ a, g a) ∧ ¬ (∀ b, ¬ g b)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨fun h => hb (h b), fun h => h a ha⟩

end Talmud.DifferentReachesOfTheKidron
