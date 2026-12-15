import VerifiedTalmud.Catalog
/-! 79b:8–10. Views: 0 Rav, 1 the first version of Rav Kahana, 2 his second version (Rav Kahana is left unnamed, as the brief requires). In accordance with Rav, when half are impure each half performs on the first Pesach by itself. In the first version the impure perform on the second Pesach; in the second they perform on neither. -/
namespace Talmud.HalfPureHalfImpureOnPesach
open Catalog

def paragraph8 : List String := ["תניא", "כוותיה", "דרב", "תניא", "כוותיה", "דרב", "כהנא", "כתרי", "לישני", "תניא", "כוותיה", "דרב", "היו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "הללו", "עושין", "לעצמן", "והללו", "עושין", "לעצמן"]
def paragraph9 : List String := ["תניא", "כלישנא", "קמא", "דרב", "כהנא", "הרי", "שהיו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "טהורין", "עושין", "את", "הראשון", "וטמאין", "עושין", "את", "השני"]
def paragraph10 : List String := ["ותניא", "כלישנא", "בתרא", "דרב", "כהנא", "הרי", "שהיו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "טהורין", "עושין", "את", "הראשון", "וטמאין", "אינן", "עושין", "לא", "את", "הראשון", "ולא", "את", "השני"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev impurePerform (view : Nat) (secondPesach : Bool) : Bool := if secondPesach then view == 1 else view == 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["כוותיה", "דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 18).take 6 = ["הללו", "עושין", "לעצמן", "והללו", "עושין", "לעצמן"]) ∧
    (impurePerform 0 false = true ∧ impurePerform 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 36).take 8 = ["טהורין", "עושין", "את", "הראשון", "וטמאין", "עושין", "את", "השני"] ∧
     (words.drop 60).take 9 = ["וטמאין", "אינן", "עושין", "לא", "את", "הראשון", "ולא", "את", "השני"]) ∧
    (impurePerform 1 true = true ∧ impurePerform 1 false = false ∧ impurePerform 2 true = false ∧ impurePerform 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfPureHalfImpureOnPesach
