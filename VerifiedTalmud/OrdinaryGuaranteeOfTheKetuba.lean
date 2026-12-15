import VerifiedTalmud.Catalog
/-! 23b:4. Model each reported asset case separately for ordinary and direct undertakings on loans and marriage contracts. Treat the stated mitzva and absence of loss as the explanation of the ordinary marriage guarantee exception. -/
namespace Talmud.OrdinaryGuaranteeOfTheKetuba
open Catalog

def words : List String := ["והלכתא", "בכולהו", "אע\"ג", "דלית", "ליה", "נמי", "משתעבד", "לבר", "מערב", "דכתובה", "דאע\"ג", "דאית", "ליה", "לא", "משתעבד", "מ\"ט", "מצוה", "קעביד", "ולא", "מידי", "חסריה"]

abbrev liable (marriage ordinary assets : Bool) := if assets then !(marriage && ordinary) else !marriage || !ordinary

theorem textualCase (m o : Bool) :
    ((words.drop 2).take 5 = ["אע\"ג", "דלית", "ליה", "נמי", "משתעבד"] ∧
     (words.drop 10).take 5 = ["דאע\"ג", "דאית", "ליה", "לא", "משתעבד"]) ∧
    (liable m o true = liable m o false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence (m o a : Bool) :
    ((words.drop 7).take 3 = ["לבר", "מערב", "דכתובה"] ∧
     (words.drop 16).take 5 = ["מצוה", "קעביד", "ולא", "מידי", "חסריה"]) ∧
    (liable m o a = false ↔ m = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> cases a <;> decide

end Talmud.OrdinaryGuaranteeOfTheKetuba
