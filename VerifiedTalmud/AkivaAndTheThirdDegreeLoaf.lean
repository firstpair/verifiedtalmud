import VerifiedTalmud.Catalog
/-! 29a:13–14. A loaf touched by an item of second-degree impurity becomes third-degree impure, as Rabbi Akiva expounds from “shall be impure”. Rabban Yoḥanan ben Zakkai ruled the loaf impure though no verse said so; the Gemara asks why, if there was no verse. -/
namespace Talmud.AkivaAndTheThirdDegreeLoaf
open Catalog

def paragraph13 : List String := ["בו", "ביום", "דרש", "רבי", "עקיבא", "וכל", "כלי", "חרש", "כו'"]
def paragraph14 : List String := ["ומאחר", "דאין", "לו", "למה", "טמא"]

def words : List String := paragraph13 ++ paragraph14
abbrev degreeAfter (touchedDegree : Nat) : Nat := touchedDegree + 1
abbrev groundless (impureRuling verse : Bool) : Bool := impureRuling && !verse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["בו", "ביום", "דרש", "רבי", "עקיבא"]) ∧
    (n = 2 → degreeAfter n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold degreeAfter
  omega

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["ומאחר", "דאין", "לו", "למה", "טמא"]) ∧
    (groundless true false = true ∧ groundless true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaAndTheThirdDegreeLoaf
