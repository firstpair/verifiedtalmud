import VerifiedTalmud.Catalog
/-! 11b:8–9, 11b:10, 11b:11–12, 11b:13. Track the amount fixed at removal of the flour handful. Loss of one before that point leaves a single handful for determination. A later loss cannot retroactively reduce the amount fixed. For equal halves lost and retained, including four reduced to two, moving loss across the operative removal changes the recorded quantity by precisely the amount lost. Compare actual removal with a proposed constructive removal upon arrival of the appointed time. Only a due but unremoved pair distinguishes them. Assume qualifying amounts and an otherwise correctly performed permitting rite. Place and time both invalidate. Only the time case alone carries the karet consequence in this comparison, completed on the next side. -/
namespace Talmud.DeterminationOfTheExtraFrankincense
open Catalog

def paragraph8 : List String := ["חיסר", "לבונתה", "[פסולה]:", "הא", "יתיר", "כשרה", "והתניא", "יתיר", "פסולה", "אמר", "רמי", "בר", "חמא", "כגון", "שהפריש", "לה", "שני", "קמצין"]
def paragraph9 : List String := ["ואמר", "רמי", "בר", "חמא", "הפריש", "לה", "שני", "קמצין", "ואבד", "אחד", "מהן", "קודם", "קמיצה", "לא", "הוקבעו", "אחר", "קמיצה", "הוקבעו"]
def paragraph10 : List String := ["ואמר", "רמי", "בר", "חמא", "הפריש", "ארבעה", "קמצין", "לשני", "בזיכין", "ואבדו", "שנים", "מהן", "קודם", "סילוק", "בזיכין", "לא", "הוקבעו", "לאחר", "סילוק", "בזיכין", "הוקבעו"]
def paragraph11 : List String := ["הא", "תו", "למה", "לי", "היינו", "הך"]
def paragraph12 : List String := ["מהו", "דתימא", "כיון", "דבריר", "קומץ", "דידה", "כיון", "שהגיע", "זמנה", "לפורקה", "כמאן", "דפריקה", "דמיא", "קמ\"ל:"]
def paragraph13 : List String := ["מתני׳", "הקומץ", "את", "המנחה", "לאכול", "שיריה", "בחוץ", "או", "כזית", "משיריה", "בחוץ", "להקטיר", "קומצה", "בחוץ", "או", "כזית", "קומצה", "בחוץ", "או", "להקטיר", "לבונתה", "בחוץ", "פסול", "ואין", "בו", "כרת", "לאכול", "שיריה", "למחר", "או", "כזית", "משיריה", "למחר", "להקטיר", "קומצה", "למחר", "או", "כזית", "מקומצה", "למחר", "או", "להקטיר", "לבונה", "למחר"]
def context12ap1 : List String := ["פיגול", "וחייבין", "עליו", "כרת"]
def context12ap2 : List String := ["זה", "הכלל", "כל", "הקומץ", "[או]", "נותן", "בכלי", "המוליך", "המקטיר", "לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת", "ובלבד", "שיקריב", "המתיר", "כמצותו"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def fixedAmount (setAside lost : Nat) (removed : Bool) :=
  if removed then setAside else setAside - lost
def consequence (place time otherwiseProper : Bool) :=
  (place || time, time && !place && otherwiseProper)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 9).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem twoHandfuls (removed : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 13).take 5 = ["כגון", "שהפריש", "לה", "שני", "קמצין"] ∧
     (words.drop 29).take 7 = ["קודם", "קמיצה", "לא", "הוקבעו", "אחר", "קמיצה", "הוקבעו"]) ∧
    (fixedAmount 2 1 removed = 1 ↔ removed = false) := by
  refine ⟨by decide, ?_⟩
  cases removed <;> decide

theorem twoBowls (n : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 40).take 8 = ["הפריש", "ארבעה", "קמצין", "לשני", "בזיכין", "ואבדו", "שנים", "מהן"] ∧
     (words.drop 53).take 4 = ["לאחר", "סילוק", "בזיכין", "הוקבעו"]) ∧
    (fixedAmount (2*n) n true = fixedAmount (2*n) n false + n) := by
  refine ⟨by decide, ?_⟩
  simp [fixedAmount] <;> omega

theorem actualRemoval (removed due : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 57).take 6 = ["הא", "תו", "למה", "לי", "היינו", "הך"] ∧
     (words.drop 69).take 8 = ["כיון", "שהגיע", "זמנה", "לפורקה", "כמאן", "דפריקה", "דמיא", "קמ\"ל:"]) ∧
    (fixedAmount 4 2 removed ≠ fixedAmount 4 2 (removed || due) ↔ due = true ∧ removed = false) := by
  refine ⟨by decide, ?_⟩
  cases removed <;> cases due <;> decide

theorem nextMishna (p t : Bool) :
    ((context12ap1.drop 0).take 4 = ["פיגול", "וחייבין", "עליו", "כרת"] ∧
     (context12ap2.drop 29).take 4 = ["ובלבד", "שיקריב", "המתיר", "כמצותו"] ∧
     (words.drop 96).take 7 = ["להקטיר", "לבונתה", "בחוץ", "פסול", "ואין", "בו", "כרת"] ∧
     (words.drop 117).take 4 = ["או", "להקטיר", "לבונה", "למחר"]) ∧
    (consequence p t true = (true,true) ↔ t = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.DeterminationOfTheExtraFrankincense
