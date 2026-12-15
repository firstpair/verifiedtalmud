import VerifiedTalmud.Catalog
/-! 100a:20–24. Under Rav’s monetary reading assume a positive admitted sum and a positive disputed balance. This models only the partial admission condition. Compare Shmuel’s garments and sheaves with Rav’s monetary valuation in both cases. -/
namespace Talmud.ReframingThePartialAdmission
open Catalog

def paragraph20 : List String := ["היו", "לו", "ב'", "עבדים", "אחד", "גדול", "ואחד", "קטן", "[וכו']:", "אמאי", "ישבע", "מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו"]
def paragraph21 : List String := ["ועוד", "הילך", "הוא"]
def paragraph22 : List String := ["ועוד", "אין", "נשבעין", "על", "העבדים"]
def paragraph23 : List String := ["אמר", "רב", "בטוענו", "דמי", "דמי", "עבד", "גדול", "דמי", "עבד", "קטן", "דמי", "שדה", "גדולה", "דמי", "שדה", "קטנה"]
def paragraph24 : List String := ["ושמואל", "אמר", "בטוענו", "כסות", "עבד", "גדול", "כסות", "עבד", "קטן", "עומרי", "שדה", "גדולה", "עומרי", "שדה", "קטנה"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev partialDebt (claimed admitted : Nat) := 0 < admitted ∧ admitted < claimed
inductive Subject where | money | garment | sheaves deriving DecidableEq
open Subject
abbrev subject (rav field : Bool) := if rav then money else if field then sheaves else garment

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 30).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 45).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 10 = ["מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו"] ∧
     (words.drop 24).take 5 = ["ועוד", "אין", "נשבעין", "על", "העבדים"] ∧
     (words.drop 29).take 4 = ["אמר", "רב", "בטוענו", "דמי"]) ∧
    (0 < a → 0 < d → partialDebt (a+d) a ∧ (a+d)-a = d) := by
  refine ⟨by decide, ?_⟩
  unfold partialDebt; omega

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 45).take 15 = ["ושמואל", "אמר", "בטוענו", "כסות", "עבד", "גדול", "כסות", "עבד", "קטן", "עומרי", "שדה", "גדולה", "עומרי", "שדה", "קטנה"]) ∧
    (subject true f = money ∧ subject false f ≠ money ∧ subject false f ≠ subject false (!f)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ReframingThePartialAdmission
