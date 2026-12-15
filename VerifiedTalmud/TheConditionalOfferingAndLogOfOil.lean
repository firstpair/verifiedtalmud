import VerifiedTalmud.Catalog
/-! 76a:11. Represent Rabbi Shimon’s stipulation as one condition governing both designations. Consider only the stated conditional. No alternative ruling is supplied in this paragraph. -/
namespace Talmud.TheConditionalOfferingAndLogOfOil
open Catalog

def words : List String := ["איתיביה", "רבי", "שמעון", "אומר", "למחרת", "מביא", "אשמו", "ולוגו", "עמו", "ואומר", "אם", "של", "מצורע", "הרי", "זה", "אשמו", "וזה", "לוגו"]

abbrev declaration (confirmed guilt oil : Prop) := confirmed → guilt ∧ oil

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (c g o : Prop) (h : declaration c g o) (hc : c) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 8 = ["אם", "של", "מצורע", "הרי", "זה", "אשמו", "וזה", "לוגו"]) ∧
    (g ∧ o) := by
  refine ⟨by decide, ?_⟩
  exact h hc

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 5 = ["הרי", "זה", "אשמו", "וזה", "לוגו"]) ∧
    (declaration False True True ∧ declaration False False False) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheConditionalOfferingAndLogOfOil
