import VerifiedTalmud.Catalog
/-! 3b:11–12. The smaller cubit is a stringency for the height of a sukkah. For the minimum size a smaller cubit is a leniency, which is the objection. -/
namespace Talmud.SukkahCubitOfFive
open Catalog

def paragraph11 : List String := ["אמת", "סוכה", "באמה", "בת", "חמשה", "למאי", "הלכתא", "לגובהה", "ולדופן", "עקומה"]
def paragraph12 : List String := ["והא", "איכא", "משך", "סוכה", "בארבע", "אמות", "דלקולא", "דתניא", "רבי", "אומר", "אומר", "אני", "כל", "סוכה", "שאין", "בה", "ד'", "אמות", "על", "ד'", "אמות", "פסולה"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 3 = ["דתניא", "רבי", "אומר"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["אמת", "סוכה", "באמה", "בת", "חמשה"]) ∧
    (c = 20 → 5 * c = 100 ∧ 5 * c < 6 * c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 8 = ["רבי", "אומר", "אומר", "אני", "כל", "סוכה", "שאין", "בה"]) ∧
    (a = 4 → 6 * a - 5 * a = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SukkahCubitOfFive
