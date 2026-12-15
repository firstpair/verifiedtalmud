import VerifiedTalmud.Catalog
/-! 6a:12–13. The first flag marks a time of need, the second that colleagues disagree. He ruled like Rabbi Eliezer (ben Hyrcanus); though his colleagues disagree, in need one may rely on him. The first flag marks a time of need, the second that colleagues disagree. Even against his colleagues, Rabbi Eliezer is worthy of reliance when there is need. -/
namespace Talmud.RebbiRelyingOnRabbiEliezer
open Catalog

def paragraph12 : List String := ["ת\"ש", "מעשה", "ועשה", "רבי", "כר\"א"]
def paragraph13 : List String := ["לאחר", "שנזכר", "אמר", "כדי", "הוא", "ר\"א", "לסמוך", "עליו"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayRely (emergency colleaguesDisagree : Bool) : Bool := emergency || !colleaguesDisagree
abbrev ruledFor (view : Nat) : Nat := view

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 1 = ["רבי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["כר\"א"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 4 = ["מעשה", "ועשה", "רבי", "כר\"א"]) ∧
    (mayRely true d = true ∧ mayRely false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 5 = ["כדי", "הוא", "ר\"א", "לסמוך", "עליו"]) ∧
    (mayRely true true = true ∧ mayRely false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RebbiRelyingOnRabbiEliezer
