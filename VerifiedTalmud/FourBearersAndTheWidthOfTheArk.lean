import VerifiedTalmud.Catalog
/-! 98b:1–3. Measure in half cubits and model each bearer as requiring one cubit. The lengthwise alternative leaves only three half cubits between the staves. Count two from each plural expression as the passage does. Divide the resulting four bearers equally between the ends. -/
namespace Talmud.FourBearersAndTheWidthOfTheArk
open Catalog

def paragraph1 : List String := ["דוחקין", "ובולטין", "בפרוכת", "ודומין", "כמין", "שני", "דדי", "אשה", "שנאמר", "(שיר", "השירים", "א,", "יג)", "צרור", "המור", "דודי", "לי", "בין", "שדי", "ילין"]
def paragraph2 : List String := ["ומנלן", "דבדיו", "לפותיא", "דארון", "הוו", "יתבי", "דילמא", "לארכו", "דארון", "הוו", "יתבי", "אמר", "ר'", "יהודה", "תרי", "גברי", "באמתא", "ופלגא", "לא", "מסתגי", "להו"]
def paragraph3 : List String := ["ומנא", "לן", "דבארבעה", "הוו", "דרו", "להו", "דכתיב", "(במדבר", "י,", "כא)", "ונסעו", "הקהתים", "תרי", "נושאי", "המקדש", "נמי", "תרי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fits (gap carriers : Nat) := 2 * carriers ≤ gap
abbrev bearers : Nat := 2 + 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 3 = ["אמר", "ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 3 = ["דוחקין", "ובולטין", "בפרוכת"] ∧
     (words.drop 26).take 5 = ["דילמא", "לארכו", "דארון", "הוו", "יתבי"] ∧
     (words.drop 34).take 7 = ["תרי", "גברי", "באמתא", "ופלגא", "לא", "מסתגי", "להו"]) ∧
    (¬ fits 3 2 ∧ fits 5 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 41).take 6 = ["ומנא", "לן", "דבארבעה", "הוו", "דרו", "להו"] ∧
     (words.drop 51).take 7 = ["ונסעו", "הקהתים", "תרי", "נושאי", "המקדש", "נמי", "תרי"]) ∧
    (a + a = bearers → a = 2 ∧ ¬ fits 3 a) := by
  refine ⟨by decide, ?_⟩
  unfold bearers fits; omega

end Talmud.FourBearersAndTheWidthOfTheArk
