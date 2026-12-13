import VerifiedTalmud.Catalog
/-! 26a:3. On the three obligations compared here, preservation of the two offering liabilities through Yom Kippur leaves just one additional premise needed for preservation of all three. That premise is the ruling transmitted in Rava’s name. The offering precedents alone permit a rule that excludes a bodily liability. Exhibit such a rule and prove that any two rules preserving both offering liabilities and excluding this case must coincide. -/
namespace Talmud.RavaAndTheLiabilityThatSurvives
open Catalog

def words : List String := ["ואמר", "רב", "תחליפא", "אבוה", "דרב", "הונא", "משמיה", "דרבא", "חייבי", "מלקיות", "שעבר", "עליהן", "יה\"כ", "חייב", "פשיטא", "מאי", "שנא", "מחייבי", "חטאות", "ואשמות", "ודאין"]

inductive Duty where
  | lashes | sin | definiteGuilt
def preserved (rule : Duty → Bool) := ∀ d, rule d = true
def offerings (rule : Duty → Bool) := rule .sin = true ∧ rule .definiteGuilt = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["דרבא"]) else
  false

theorem textualCase (r : Duty → Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["חייבי", "מלקיות", "שעבר", "עליהן", "יה\"כ", "חייב"] ∧
     (words.drop 15).take 6 = ["מאי", "שנא", "מחייבי", "חטאות", "ואשמות", "ודאין"]) ∧
    (offerings r → (preserved r ↔ r .lashes = true)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨s,g⟩
  constructor
  · intro h; exact h .lashes
  · intro h d; cases d <;> assumption

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 7 = ["פשיטא", "מאי", "שנא", "מחייבי", "חטאות", "ואשמות", "ודאין"]) ∧
    (∃ r, offerings r ∧ ¬ preserved r ∧ ∀ t, offerings t → ¬ preserved t → t = r) := by
  refine ⟨by decide, ?_⟩
  let r : Duty → Bool := fun d => match d with | .lashes => false | _ => true
  refine ⟨r,⟨rfl,rfl⟩,fun h => Bool.false_ne_true (h .lashes),?_⟩
  intro t ht nh
  have h := mt ((textualCase t).2 ht).mpr nh
  funext d
  cases d
  · exact Bool.eq_false_iff.mpr h
  · exact ht.1
  · exact ht.2

end Talmud.RavaAndTheLiabilityThatSurvives
