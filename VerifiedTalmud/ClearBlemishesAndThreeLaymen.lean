import VerifiedTalmud.Catalog
/-! 36b:18–19. Model the lay panel rule outside the land with a minimum of three and assume the other conditions hold. The clarification excludes unclear blemishes. Rabbi Yose’s stricter position requires an expert even for clear ones. -/
namespace Talmud.ClearBlemishesAndThreeLaymen
open Catalog

def paragraph18 : List String := ["מאי", "קמ\"ל", "תנינא", "בכור", "שנסמית", "עינו", "ושנקטעה", "ידו", "ושנשתברה", "רגלו", "הרי", "זה", "ישחט", "על", "פי", "ג'", "בני", "הכנסת"]
def paragraph19 : List String := ["אי", "ממתניתין", "הוה", "אמינא", "בח\"ל", "אפי'", "מומין", "שאין", "מובהקין", "והאי", "דקתני", "מובהקין", "להודיעך", "כחו", "דר'", "יוסי", "קמ\"ל"]

def words : List String := paragraph18 ++ paragraph19
def panelSuffices (requiresExpert obvious : Bool) (count : Nat) :=
  !requiresExpert && obvious && decide (3 ≤ count)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 8 = ["הרי", "זה", "ישחט", "על", "פי", "ג'", "בני", "הכנסת"]) ∧
    (panelSuffices false true n = true ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [panelSuffices]

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 3 = ["מומין", "שאין", "מובהקין"] ∧
     (words.drop 30).take 4 = ["להודיעך", "כחו", "דר'", "יוסי"]) ∧
    (panelSuffices false false n = false ∧ panelSuffices true true n = false) := by
  refine ⟨by decide, ?_⟩
  simp [panelSuffices]

end Talmud.ClearBlemishesAndThreeLaymen
