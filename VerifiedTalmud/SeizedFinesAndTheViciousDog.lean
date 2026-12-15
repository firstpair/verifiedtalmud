import VerifiedTalmud.Catalog
/-! 41b:8–9. The first flag marks that he seized property, the second that the claim is a fine. Babylonian courts do not collect fines but do not repossess what the injured party seized. The first flag marks that he keeps the dangerous thing, the second that he removed it. Following Rabbi Natan, one may not keep a vicious dog or an unsteady ladder at home, so he is excommunicated until he removes it. -/
namespace Talmud.SeizedFinesAndTheViciousDog
open Catalog

def paragraph8 : List String := ["ואי", "תפס", "לא", "מפקינן", "מיניה", "ואי", "אמר", "אקבעו", "לי", "זימנא", "לארץ", "ישראל", "מקבעינן", "ליה", "ואי", "לא", "אזיל", "משמתינן", "ליה"]
def paragraph9 : List String := ["בין", "כך", "ובין", "כך", "משמתינן", "ליה", "דאמרינן", "ליה", "סליק", "הזיקך", "מדרבי", "נתן", "דתניא", "ר'", "נתן", "אומר", "מנין", "שלא", "יגדל", "אדם", "כלב", "רע", "בתוך", "ביתו", "ולא", "יעמיד", "סולם", "רעוע", "בתוך", "ביתו", "שנאמר", "(דברים", "כב,", "ח)", "ולא", "תשים", "דמים", "בביתך:"]

def words : List String := paragraph8 ++ paragraph9
abbrev repossess (seized isFine : Bool) : Bool := seized && !isFine
abbrev excommunicate (keepsDanger removed : Bool) : Bool := keepsDanger && !removed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 32).take 3 = ["ר'", "נתן", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 5 = ["ואי", "תפס", "לא", "מפקינן", "מיניה"]) ∧
    (repossess true true = false ∧ repossess s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 35).take 8 = ["מנין", "שלא", "יגדל", "אדם", "כלב", "רע", "בתוך", "ביתו"]) ∧
    (excommunicate true r = !r ∧ excommunicate false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SeizedFinesAndTheViciousDog
