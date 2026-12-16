import VerifiedTalmud.Catalog
/-! 142a:20. The aligned text identifies Rabbi Yehuda and Rabbi Shimon ben Elazar. The continuation on 142b separates sufficiency of mental designation from an additional preference for physical removal. Track the shared premise first and the extra recommendation second. The second flag records whether that extra recommendation is stated. It makes no difference to agreement about the sufficiency of designation. Silence is not a prohibition. -/
namespace Talmud.AgreementAboutMentalDesignation
open Catalog

def words : List String := ["ומי", "סבר", "ליה", "כוותיה"]

abbrev agrees881 (a b : Bool × Bool) := a.1 = b.1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["סבר"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 1 = ["כוותיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 4 = ["ומי", "סבר", "ליה", "כוותיה"]) ∧
    (agrees881 (true,true) (true,false) ∧ (true,true) ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 4 = ["ומי", "סבר", "ליה", "כוותיה"]) ∧
    (agrees881 (a,true) (b,false) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AgreementAboutMentalDesignation
