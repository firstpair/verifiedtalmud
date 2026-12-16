import VerifiedTalmud.Catalog
/-! 61a:15. Rabbi Yaakov taught the dispute for oil as well. Rabbi Meir restarts the interrupted series while Rabbi Elazar and Rabbi Shimon retain completed presentations. Before any presentation has been completed, the prescriptions coincide. -/
namespace Talmud.TheCorrectedReportAboutLugin
open Catalog

def words : List String := ["אימא", "לי", "שנה", "ר'", "יעקב", "בלוגין"]

abbrev remaining230 (resume : Bool) (total done : Nat) := if resume then total - done else total

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 3).take 2 = ["ר'", "יעקב"]) else
  false

theorem textualCase (d t : Nat) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 0).take 6 = ["אימא", "לי", "שנה", "ר'", "יעקב", "בלוגין"]) ∧
    (0 < d → d < t → remaining230 true t d < remaining230 false t d) := by
  refine ⟨by decide, ?_⟩
  simp [remaining230] <;> omega

theorem consequence (t : Nat) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 2).take 4 = ["שנה", "ר'", "יעקב", "בלוגין"]) ∧
    (remaining230 true t 0 = remaining230 false t 0) := by
  refine ⟨by decide, ?_⟩
  simp [remaining230]

end Talmud.TheCorrectedReportAboutLugin
