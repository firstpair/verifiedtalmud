import VerifiedTalmud.Catalog
/-! 78b:8–9. Fix the sale during marriage. The flags record recovery after death and a claim to the land itself. Test all combinations of time and object. These relations classify the two cited claims only. -/
namespace Talmud.TheLifetimeClaimAndTheUshaEnactment
open Catalog

def paragraph8 : List String := ["משניסת", "אלו", "ואלו", "מודים:", "לימא", "תנינא", "לתקנת", "אושא", "דא\"ר", "יוסי", "בר'", "חנינא", "באושא", "התקינו", "האשה", "שמכרה", "בנכסי", "מלוג", "בחיי", "בעלה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]
def paragraph9 : List String := ["מתניתין", "בחייה", "ולפירות", "תקנת", "אושא", "בגופה", "של", "קרקע", "ולאחר", "מיתה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev mishna59 (after land : Bool) := !after && !land
abbrev usha59 (after land : Bool) := after && land

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 9).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (d l : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 12).take 13 = ["באושא", "התקינו", "האשה", "שמכרה", "בנכסי", "מלוג", "בחיי", "בעלה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]) ∧
    (usha59 d l = true ↔ d = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

theorem consequence (d l : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 25).take 10 = ["מתניתין", "בחייה", "ולפירות", "תקנת", "אושא", "בגופה", "של", "קרקע", "ולאחר", "מיתה:"]) ∧
    (mishna59 d l = true → usha59 d l = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.TheLifetimeClaimAndTheUshaEnactment
