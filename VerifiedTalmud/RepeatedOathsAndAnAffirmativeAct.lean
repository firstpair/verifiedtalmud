import VerifiedTalmud.Catalog
/-! 3b:14. The same loaf and the same prohibited act give no additional scope. Count violations in the anonymous Mishnah that Rabbi Yoḥanan invokes. A hypothetical independent scope serves only as a comparison. Distinguish deliberately eating against a negative oath from failing to eat after a promise. The inference at 4a:2 limits lashes in the cited comparison to the case involving an act. -/
namespace Talmud.RepeatedOathsAndAnAffirmativeAct
open Catalog

def words : List String := ["אלא", "האי", "סתמא", "אשכח", "שבועה", "שלא", "אוכל", "ככר", "זו", "שבועה", "שלא", "אוכלנה", "ואכלה"]

def context3bp9 : List String := ["רבי", "יוחנן", "סתמא", "אחרינא", "אשכח"]
def context4ap1 : List String := ["אינו", "חייב", "אלא", "אחת", "זו", "היא", "שבועת", "ביטוי", "שחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "קרבן", "עולה", "ויורד"]
def context4ap2 : List String := ["זו", "היא", "דחייבין", "על", "זדונה", "מכות", "אבל", "אוכל", "ולא", "אכל", "לא", "לקי"]
def count (ate newScope : Bool) : Nat := if ate then (if newScope then 2 else 1) else 0
def statedLashes (act intentional : Bool) := act && intentional
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context3bp9.drop 0).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (ate : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 9 = ["שבועה", "שלא", "אוכל", "ככר", "זו", "שבועה", "שלא", "אוכלנה", "ואכלה"]) ∧
    (((context4ap1.drop 0).take 4 = ["אינו", "חייב", "אלא", "אחת"]) ∧ ((count ate false = 1 ↔ ate = true) ∧ count ate false ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases ate <;> decide

theorem consequence (intent : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אלא", "האי", "סתמא", "אשכח"] ∧
     (words.drop 12).take 1 = ["ואכלה"]) ∧
    (((context4ap1.drop 9).take 8 = ["על", "זדונה", "מכות", "ועל", "שגגתה", "קרבן", "עולה", "ויורד"] ∧ (context4ap2.drop 6).take 6 = ["אבל", "אוכל", "ולא", "אכל", "לא", "לקי"]) ∧ (statedLashes true intent ≠ statedLashes false intent ↔ intent = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases intent <;> decide

end Talmud.RepeatedOathsAndAnAffirmativeAct
