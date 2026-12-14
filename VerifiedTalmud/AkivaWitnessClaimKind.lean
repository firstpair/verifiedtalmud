import VerifiedTalmud.Catalog
/-! 34a:9–11. Model only the distinction by claim type. The reversed reading also assigns exactly one liability, so an extra premise is needed. For either kind of claim, agreement with the stated classification fixes the orientation of the entire two-case table. -/
namespace Talmud.AkivaWitnessClaimKind
open Catalog

def paragraph9 : List String := ["ר\"ע", "אומר", "(ויקרא", "ה,", "ה)", "והיה", "כי", "יאשם", "לאחת", "מאלה", "יש", "מאלה", "שהוא", "חייב", "ויש", "מאלה", "שהוא", "פטור", "הא", "כיצד", "תבעו", "ממון", "חייב", "תבעו", "ד\"א", "פטור"]
def paragraph10 : List String := ["איפוך", "אנא"]
def paragraph11 : List String := ["ר\"ע", "אאואין", "דר\"א", "סמיך"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev reading (reversed money : Bool) := if reversed then !money else money

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 30).take 1 = ["דר\"א"]) else
  false

theorem textualCase (reversed : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 6 = ["תבעו", "ממון", "חייב", "תבעו", "ד\"א", "פטור"] ∧
     (words.drop 26).take 2 = ["איפוך", "אנא"]) ∧
    (reading reversed true ≠ reading reversed false) := by
  refine ⟨by decide, ?_⟩
  cases reversed <;> decide

theorem consequence (reversed money : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 4 = ["ר\"ע", "אאואין", "דר\"א", "סמיך"]) ∧
    (reading reversed money = money ↔ reversed = false) := by
  refine ⟨by decide, ?_⟩
  cases reversed <;> cases money <;> decide

end Talmud.AkivaWitnessClaimKind
