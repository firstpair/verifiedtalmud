import VerifiedTalmud.Catalog
/-! 87b:14–15. The first flag says the derivation from “sickle” is already in place, the second that the produce is obligated in ḥalla. Read alone, kama means standing grain obligated in ḥalla. Rabbi Yitzḥak is the Amora Rabbi Yitzḥak. Once “sickle” includes everything harvested with a sickle, kama covers produce not obligated in ḥalla; only before that derivation, and for produce without ḥalla, is it excluded. -/
namespace Talmud.StandingGrainIncludesAllNeedingASickle
open Catalog

def paragraph14 : List String := ["אלא", "אמר", "ר'", "יצחק", "אמר", "קרא", "קמה", "לרבות", "כל", "בעלי", "קמה", "והא", "אמרת", "קמה", "קמה", "דמיחייבא", "בחלה"]
def paragraph15 : List String := ["הני", "מילי", "מקמי", "דניתי", "חרמש", "השתא", "דאתי", "חרמש", "איתרבי", "ליה", "כל", "דבר", "חרמש", "ואף", "על", "גב", "דלא", "מיחייב", "בחלה", "קמה", "למה", "לי", "לרבות", "כל", "בעלי", "קמה"]

def words : List String := paragraph14 ++ paragraph15
abbrev includedByKama (afterSickle challahObligated : Bool) : Bool := afterSickle || challahObligated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 3).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 6).take 5 = ["קמה", "לרבות", "כל", "בעלי", "קמה"]) ∧
    (includedByKama false true = true ∧ includedByKama false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 25).take 11 = ["איתרבי", "ליה", "כל", "דבר", "חרמש", "ואף", "על", "גב", "דלא", "מיחייב", "בחלה"]) ∧
    (includedByKama a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StandingGrainIncludesAllNeedingASickle
