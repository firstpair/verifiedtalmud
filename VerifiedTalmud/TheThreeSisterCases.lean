import VerifiedTalmud.Catalog
/-! 109a:13. For the cases listed here use one for a rabbinic marriage and two for an adult marriage of Torah force. Both equal pairs have rank one and receive the same exemption. The minor is widowed and the surviving brother is married to the adult. Reversing the ranks falls outside this comparison, without determining the converse ruling. -/
namespace Talmud.TheThreeSisterCases
open Catalog

def words : List String := ["מתני׳", "שני", "אחין", "נשואין", "לשתי", "אחיות", "קטנות", "ומת", "בעלה", "של", "אחת", "מהן", "הלזו", "תצא", "משום", "אחות", "אשה", "וכן", "שתי", "חרשות", "גדולה", "וקטנה", "מת", "בעלה", "של", "קטנה", "תצא", "הקטנה", "משום", "אחות", "אשה"]

abbrev exempt328 (widow surviving : Nat) := widow ≤ surviving

theorem textualCase  :
    ((words.drop 1).take 6 = ["שני", "אחין", "נשואין", "לשתי", "אחיות", "קטנות"] ∧
     (words.drop 17).take 3 = ["וכן", "שתי", "חרשות"]) ∧
    (exempt328 1 1 ∧ (words.filter (fun x => x == "אחות")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 11 = ["גדולה", "וקטנה", "מת", "בעלה", "של", "קטנה", "תצא", "הקטנה", "משום", "אחות", "אשה"]) ∧
    (exempt328 1 2 ∧ ¬ exempt328 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeSisterCases
