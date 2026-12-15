import VerifiedTalmud.Catalog
/-! 140a:11–12. The first flag marks soaking in lukewarm water, the second placing it into vinegar like a spice. Only the vinegar is permitted. The first flag marks sifting, the second placing the straw into the trough with the sieve. One may carry it in a sieve to the trough, but not sift it. -/
namespace Talmud.SoakingAsafoetidaAndSiftingStraw
open Catalog

def paragraph11 : List String := ["מתני׳", "אין", "שורין", "את", "החילתית", "בפושרין", "אבל", "נותן", "לתוך", "החומץ", "ואין", "שולין", "את", "הכרשינין", "ולא", "שפין", "אותן", "אבל", "נותן", "לתוך", "הכברה", "או", "לתוך", "הכלכלה"]
def paragraph12 : List String := ["אין", "כוברין", "את", "התבן", "בכברה", "ולא", "יתננו", "על", "גבי", "מקום", "גבוה", "בשביל", "שירד", "המוץ", "אבל", "נוטל", "הוא", "בכברה", "ונותן", "לתוך", "האיבוס:"]

def words : List String := paragraph11 ++ paragraph12
abbrev soakAllowed (lukewarm vinegar : Bool) : Bool := vinegar && !lukewarm
abbrev strawAllowed (sifting intoTrough : Bool) : Bool := !sifting && intoTrough

theorem textualCase (v : Bool) :
    ((words.drop 1).take 9 = ["אין", "שורין", "את", "החילתית", "בפושרין", "אבל", "נותן", "לתוך", "החומץ"]) ∧
    (soakAllowed false true = true ∧ soakAllowed true v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (t : Bool) :
    ((words.drop 24).take 5 = ["אין", "כוברין", "את", "התבן", "בכברה"]) ∧
    (strawAllowed false true = true ∧ strawAllowed true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SoakingAsafoetidaAndSiftingStraw
