import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:20–24. Apply Rabba bar Natan’s mismatched-claims principle with proof absent. The baraita allows retaining a prior seizure in the alternative amount. The court would not newly award that sum. Take both amounts as computed under the conflicting assignments of the oxen. In the parallel response on the next page, holding the disputed amount matters only without proof and with a positive alternative. -/
namespace Talmud.SeizureInTheTwoDamageDisputes
open Catalog

def paragraph20 : List String := ["תנן", "היו", "הניזקין", "שנים", "אחד", "גדול", "ואחד", "קטן", "וכו'", "הא", "לא", "מייתי", "ראיה", "שקיל", "כדקאמר", "מזיק", "אמאי", "חטים", "ושעורים", "נינהו"]
def paragraph21 : List String := ["ראוי", "ליטול", "ואין", "לו"]
def paragraph22 : List String := ["והתניא", "הרי", "זה", "משתלם", "על", "הקטן", "מן", "הגדול", "ולגדול", "מן", "הקטן"]
def paragraph23 : List String := ["דתפס"]
def paragraph24 : List String := ["תנן", "היה", "אחד", "תם", "ואחד", "מועד", "הניזק", "אומר", "מועד", "הזיק", "את", "הגדול", "ותם", "את", "הקטן", "והמזיק", "אומר", "לא", "כי", "אלא", "תם", "את", "הגדול", "ומועד", "את", "הקטן", "המוציא", "מחבירו", "עליו", "הראיה", "הא", "לא", "מייתי", "ראיה", "שקיל", "כדקאמר", "מזיק", "ואמאי", "חטין", "ושעורין", "נינהו"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
def context35bp18 : List String := ["גופא", "אמר", "רבה", "בר", "נתן", "טענו", "חטין", "והודה", "לו", "בשעורין", "פטור", "מאי", "קמ\"ל", "תנינא", "טענו", "חטין", "והודה", "לו", "בשעורין", "פטור"]
def context35bp19 : List String := ["אי", "מהתם", "הוה", "אמינא", "פטור", "מדמי", "חטין", "וחייב", "בדמי", "שעורין", "קמ\"ל", "דפטור", "לגמרי"]
def context36ap1 : List String := ["ראוי", "ליטול", "ואין", "לו", "והתניא", "הרי", "זה", "משתלם", "לקטן", "מן", "המועד", "ולגדול", "מן", "התם", "דתפס:"]
def keep (proved held : Bool) (claim alternative : Nat) :=
  if proved then claim else if held then alternative else 0
def inPassage (p : Person) : Bool :=
  if p = «rabba-b-natan» then decide ((context35bp18.drop 1).take 4 = ["אמר", "רבה", "בר", "נתן"]) else
  false

theorem textualCase (c a : Nat) :
    (inPassage «rabba-b-natan» = true ∧
     (words.drop 1).take 7 = ["היו", "הניזקין", "שנים", "אחד", "גדול", "ואחד", "קטן"] ∧
     (words.drop 17).take 3 = ["חטים", "ושעורים", "נינהו"] ∧
     (words.drop 20).take 4 = ["ראוי", "ליטול", "ואין", "לו"] ∧
     (words.drop 27).take 8 = ["משתלם", "על", "הקטן", "מן", "הגדול", "ולגדול", "מן", "הקטן"] ∧
     (words.drop 35).take 1 = ["דתפס"]) ∧
    (((context35bp19.drop 10).take 3 = ["קמ\"ל", "דפטור", "לגמרי"]) ∧ (keep false true c a - keep false false c a = a ∧ keep false true c a ≤ a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [keep]

theorem consequence (proof : Bool) (c a : Nat) :
    (inPassage «rabba-b-natan» = true ∧
     (words.drop 37).take 5 = ["היה", "אחד", "תם", "ואחד", "מועד"] ∧
     (words.drop 62).take 4 = ["המוציא", "מחבירו", "עליו", "הראיה"] ∧
     (words.drop 74).take 3 = ["חטין", "ושעורין", "נינהו"]) ∧
    (((context35bp19.drop 10).take 3 = ["קמ\"ל", "דפטור", "לגמרי"] ∧ (context36ap1.drop 0).take 4 = ["ראוי", "ליטול", "ואין", "לו"] ∧ (context36ap1.drop 5).take 10 = ["הרי", "זה", "משתלם", "לקטן", "מן", "המועד", "ולגדול", "מן", "התם", "דתפס:"]) ∧ (keep proof true c a ≠ keep proof false c a ↔ proof = false ∧ 0 < a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases proof <;> simp [keep]
  <;> omega

end Talmud.SeizureInTheTwoDamageDisputes
