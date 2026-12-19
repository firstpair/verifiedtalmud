import VerifiedTalmud.Catalog
/-! 2b:3–4. The flag says whether succession is in one month. Separate years. -/
namespace Talmud.KingsDyingInAdar
open Catalog

def paragraph3 : List String := ["ת\"ר", "מת", "באדר", "ועמד", "אחר", "תחתיו", "באדר", "מונין", "שנה", "לזה", "ולזה", "מת", "בניסן", "ועמד", "אחר", "תחתיו", "בניסן", "מונין", "שנה", "לזה", "ולזה", "מת", "באדר", "ועמד", "אחר", "תחתיו", "בניסן", "מונין", "ראשונה", "לראשון", "ושניה", "לשני"]
def paragraph4 : List String := ["אמר", "מר", "מת", "באדר", "ועמד", "אחר", "תחתיו", "באדר", "מונין", "שנה", "לזה", "ולזה", "פשיטא", "מהו", "דתימא", "שתא", "לבי", "תרי", "לא", "מנינן", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4
abbrev years3998 (sameMonth : Bool) : Nat := if sameMonth then 1 else 2

theorem textualCase  :
    ((words.drop 1).take 10 = ["מת", "באדר", "ועמד", "אחר", "תחתיו", "באדר", "מונין", "שנה", "לזה", "ולזה"]) ∧
    (years3998 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 11 = ["מת", "באדר", "ועמד", "אחר", "תחתיו", "בניסן", "מונין", "ראשונה", "לראשון", "ושניה", "לשני"]) ∧
    (years3998 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingsDyingInAdar
