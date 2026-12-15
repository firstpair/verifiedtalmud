import VerifiedTalmud.Catalog
/-! 68a:3–5. In the initial reading that class permits entry to the Levite camp. Hold this reading fixed. Fix the initial argument for admission and vary the alternative classification by relevant resemblance. -/
namespace Talmud.CampClassificationAndRelativeSeverity
open Catalog

def paragraph3 : List String := ["מיתיבי", "מצורע", "חמור", "מזב", "וזב", "חמור", "מטמא", "מת", "יצא", "בעל", "קרי", "שטמא", "מת", "חמור", "ממנו"]
def paragraph4 : List String := ["מאי", "יצא", "לאו", "יצא", "מכלל", "זב", "ובא", "לכלל", "טמא", "מת", "דהא", "טמא", "מת", "חמור", "ממנו", "ומותר", "במחנה", "לויה"]
def paragraph5 : List String := ["לא", "יצא", "ממחנה", "טמא", "מת", "ונכנס", "למחנה", "זב", "ואע\"ג", "דטמא", "מת", "חמור", "ממנו", "(דמותר)", "במחנה", "לויה", "למאי", "דדמי", "לי'", "מדמינן", "ליה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev leviteAccess (likeCorpse likeZav useSimilarity : Bool) := if useSimilarity then !likeZav else likeCorpse

theorem textualCase (z : Bool) :
    ((words.drop 18).take 7 = ["יצא", "מכלל", "זב", "ובא", "לכלל", "טמא", "מת"] ∧
     (words.drop 30).take 3 = ["ומותר", "במחנה", "לויה"]) ∧
    (leviteAccess true z false = true ∧ leviteAccess false z false = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (z : Bool) :
    ((words.drop 38).take 3 = ["ונכנס", "למחנה", "זב"] ∧
     (words.drop 49).take 5 = ["למאי", "דדמי", "לי'", "מדמינן", "ליה"]) ∧
    (leviteAccess true z false ≠ leviteAccess true z true ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.CampClassificationAndRelativeSeverity
