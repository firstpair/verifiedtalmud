import VerifiedTalmud.Catalog
/-! 101b:7. Follow the aligned account of Yehuda’s argument from Jacob’s children. Earlier coverage adds a case if it persists and current eligibility alone would exclude it. Test the two premises of the argument, leaving acceptance of the argument separate. -/
namespace Talmud.YehudasArgumentFromTheChildrenOfJacob
open Catalog

def words : List String := ["אמר", "רבי", "יהודה", "והלא", "מבני", "יעקב", "[וכו']:"]

abbrev roles := [«rabbi-yehudah-b-ilai»,«jacob»]
abbrev covered (earlier survives current : Bool) := current || (earlier && survives)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «jacob» then decide ((words.drop 5).take 1 = ["יעקב"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבי", "יהודה", "והלא", "מבני", "יעקב"]) ∧
    (roles.Nodup ∧ (covered true s c ≠ covered false s c ↔ s = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 3).take 3 = ["והלא", "מבני", "יעקב"]) ∧
    (covered e s false = true ↔ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.YehudasArgumentFromTheChildrenOfJacob
