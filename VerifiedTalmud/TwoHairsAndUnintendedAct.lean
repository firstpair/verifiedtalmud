import VerifiedTalmud.Catalog
/-! 25a:7–8. The Gemara infers this view from Rav’s agreement with him and then challenges it. The second flag adopts it. The baraita speaks of two hairs with black tips; Rabbi Yosei ben HaMeshullam lets them be cut with scissors. -/
namespace Talmud.TwoHairsAndUnintendedAct
open Catalog

def paragraph7 : List String := ["ומדרב", "סבר", "כר'", "יוסי", "בן", "המשולם", "ר'", "יוסי", "בן", "המשולם", "סבר", "לה", "כרב", "וסבר", "ר'", "יוסי", "בן", "המשולם", "דבר", "שאין", "מתכוין", "אסור"]
def paragraph8 : List String := ["והתניא", "שתי", "שערות", "עיקרן", "מאדים", "וראשן", "משחיר", "ר'", "יוסי", "בן", "המשולם", "אומר", "גוזז", "במספרים", "ואינו", "חושש"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenAct (intended unintendedForbidden : Bool) := intended || unintendedForbidden
abbrev disqualifying (blackHairs : Nat) : Bool := decide (2 ≤ blackHairs)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ומדרב"]) else
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 3).take 3 = ["יוסי", "בן", "המשולם"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 18).take 4 = ["דבר", "שאין", "מתכוין", "אסור"]) ∧
    (forbiddenAct false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 23).take 6 = ["שתי", "שערות", "עיקרן", "מאדים", "וראשן", "משחיר"]) ∧
    (disqualifying 2 = true ∧ disqualifying 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHairsAndUnintendedAct
