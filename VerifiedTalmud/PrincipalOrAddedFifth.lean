import VerifiedTalmud.Catalog
/-! 53b:8. Counting complete perutot in each amount, Reish Lakish’s shortfall alone applies precisely when the principal reaches a peruta but the added fifth does not. Since the addition is no larger than the principal, every shortfall under Rabbi Yoḥanan’s reading is also a shortfall under Reish Lakish’s. -/
namespace Talmud.PrincipalOrAddedFifth
open Catalog

def words : List String := ["ת\"ר", "(ויקרא", "כז,", "לא)", "אם", "גאל", "יגאל", "איש", "ממעשרו", "ממעשרו", "ולא", "כל", "מעשרו", "פרט", "למעשר", "שני", "שאין", "בו", "שוה", "פרוטה", "איתמר", "רב", "אמי", "אמר", "אין", "בו", "רב", "אסי", "אמר", "אין", "בחומשו", "רבי", "יוחנן", "אמר", "אין", "בו", "רבי", "שמעון", "בן", "לקיש", "אמר", "אין", "בחומשו"]

def smallPrincipal (principal : Nat) := principal < 1
def smallAddition (additional : Nat) := additional < 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 36).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (a p : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 12 = ["רבי", "יוחנן", "אמר", "אין", "בו", "רבי", "שמעון", "בן", "לקיש", "אמר", "אין", "בחומשו"]) ∧
    ((smallAddition a ∧ ¬ smallPrincipal p) ↔ a = 0 ∧ 1 ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold smallAddition smallPrincipal
  omega

theorem consequence (a p : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 7 = ["פרט", "למעשר", "שני", "שאין", "בו", "שוה", "פרוטה"] ∧
     (words.drop 31).take 12 = ["רבי", "יוחנן", "אמר", "אין", "בו", "רבי", "שמעון", "בן", "לקיש", "אמר", "אין", "בחומשו"]) ∧
    (a ≤ p → smallPrincipal p → smallAddition a) := by
  refine ⟨by decide, ?_⟩
  unfold smallPrincipal smallAddition
  omega

end Talmud.PrincipalOrAddedFifth
