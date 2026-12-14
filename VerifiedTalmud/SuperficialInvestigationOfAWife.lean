import VerifiedTalmud.Catalog
/-! 58b:1–2. Code 1 stands for a possible defect that abrogates the betrothal. For Rav Shmuel bar Yehuda both the earlier and the later ruling rest on that concern, so the Gemara asks what difference remains. The first flag marks an investigation made only by his female relatives, the second the view that such an investigation counts. One Sage holds it counts as an investigation, the other that it does not. -/
namespace Talmud.SuperficialInvestigationOfAWife
open Catalog

def paragraph1 : List String := ["אלא", "לרב", "שמואל", "בר", "יהודה", "קמייתא", "משום", "סימפון", "ובתרייתא", "משום", "סימפון", "מאי", "בינייהו"]
def paragraph2 : List String := ["איכא", "בינייהו", "בדיקת", "חוץ", "מר", "סבר", "בדיקת", "חוץ", "שמה", "בדיקה", "ומר", "סבר", "בדיקת", "חוץ", "לא", "שמה", "בדיקה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev reasonCode (_first : Bool) : Nat := 1
abbrev investigationCounts (external firstSageView : Bool) := !external || firstSageView

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 1).take 4 = ["לרב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 5).take 6 = ["קמייתא", "משום", "סימפון", "ובתרייתא", "משום", "סימפון"]) ∧
    (reasonCode true = 1 ∧ reasonCode false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 17).take 6 = ["מר", "סבר", "בדיקת", "חוץ", "שמה", "בדיקה"]) ∧
    (investigationCounts true true = true ∧ investigationCounts true false = false ∧ investigationCounts false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SuperficialInvestigationOfAWife
