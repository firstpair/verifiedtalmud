import VerifiedTalmud.Catalog
/-! 29b:8–9. The first flag marks an oath spoken by the man himself, the second that he answered amen to an oath administered by another. The mishna makes him liable in either case. Answering amen after an oath is like uttering the oath oneself, as the suspected wife says “amen, amen”: the two routes to liability are equivalent. -/
namespace Talmud.AmenAfterAnOath
open Catalog

def paragraph8 : List String := ["אחת", "זו", "ואחת", "זו", "המושבע", "מפי", "אחרים", "חייב", "(אם)", "לא", "אכלתי", "היום", "ולא", "הנחתי", "תפלין", "היום", "משביעך", "אני", "ואמר", "אמן", "חייב:"]
def paragraph9 : List String := ["גמ׳", "אמר", "שמואל", "כל", "העונה", "אמן", "אחר", "שבועה", "כמוציא", "שבועה", "בפיו", "דמי", "דכתיב", "(במדבר", "ה,", "כב)", "ואמרה", "האשה", "אמן", "אמן"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable (ownMouth answeredAmen : Bool) : Bool := ownMouth || answeredAmen

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 4 = ["משביעך", "אני", "ואמר", "אמן"]) ∧
    (liable o true = true ∧ liable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 9 = ["כל", "העונה", "אמן", "אחר", "שבועה", "כמוציא", "שבועה", "בפיו", "דמי"]) ∧
    (liable false true = liable true a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AmenAfterAnOath
