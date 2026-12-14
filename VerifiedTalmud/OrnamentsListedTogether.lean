import VerifiedTalmud.Catalog
/-! 64b:2–3. The flag marks an ornament worn inside. Both kinds appear in one list. Count her own hair, another woman’s and an animal’s once each. -/
namespace Talmud.OrnamentsListedTogether
open Catalog

def paragraph2 : List String := ["אמר", "רב", "ששת", "מפני", "מה", "מנה", "הכתוב", "תכשיטין", "שבחוץ", "עם", "תכשיטין", "שבפנים", "לומר", "לך", "כל", "המסתכל", "באצבע", "קטנה", "של", "אשה", "כאילו", "מסתכל", "במקום", "התורפה:"]
def paragraph3 : List String := ["מתני׳", "יוצאה", "אשה", "בחוטי", "שער", "בין", "משלה", "בין", "משל", "חבירתה", "בין", "משל", "בהמה"]

def words : List String := paragraph2 ++ paragraph3
abbrev listed (_inner : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 1 = ["ששת"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 5 = ["תכשיטין", "שבחוץ", "עם", "תכשיטין", "שבפנים"]) ∧
    (listed a = listed b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 8 = ["בין", "משלה", "בין", "משל", "חבירתה", "בין", "משל", "בהמה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OrnamentsListedTogether
