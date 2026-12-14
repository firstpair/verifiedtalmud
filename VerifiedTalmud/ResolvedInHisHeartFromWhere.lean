import VerifiedTalmud.Catalog
/-! 26b:9–10. The first flag says he resolved the oath in his heart, the second that he expressed it with his lips. Shmuel requires the expression with the lips. The baraita derives liability also for one who resolved in his heart; only one who neither resolved nor spoke is free. This is the objection to Shmuel. -/
namespace Talmud.ResolvedInHisHeartFromWhere
open Catalog

def paragraph9 : List String := ["אמר", "שמואל", "גמר", "בלבו", "צריך", "שיוציא", "בשפתיו", "שנאמר", "(ויקרא", "ה,", "ד)", "לבטא", "בשפתים"]
def paragraph10 : List String := ["מיתיבי", "בשפתים", "ולא", "בלב", "גמר", "בלבו", "מנין", "ת\"ל", "(ויקרא", "ה,", "ד)", "לכל", "אשר", "יבטא", "האדם", "בשבועה"]

def words : List String := paragraph9 ++ paragraph10
abbrev bindsForShmuel (resolved expressed : Bool) : Bool := resolved && expressed
abbrev liableForBaraita (resolved expressed : Bool) : Bool := resolved || expressed

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["גמר", "בלבו", "צריך", "שיוציא", "בשפתיו"]) ∧
    (bindsForShmuel true false = false ∧ liableForBaraita true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 3 = ["גמר", "בלבו", "מנין"]) ∧
    (liableForBaraita a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ResolvedInHisHeartFromWhere
