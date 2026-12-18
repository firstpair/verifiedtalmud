import VerifiedTalmud.Catalog
/-! 13a:10–11. The flag says whether the rite is collection. “They shall present” is collection. -/
namespace Talmud.CollectionIsPresenting
open Catalog

def paragraph10 : List String := ["גמ׳", "וקבלה", "מי", "פסלה"]
def paragraph11 : List String := ["והתניא", "(ויקרא", "א,", "ה)", "והקריבו", "זו", "קבלת", "הדם", "אתה", "אומר", "קבלת", "הדם", "או", "אינו", "אלא", "זריקה", "כשהוא", "אומר", "וזרקו", "הרי", "זריקה", "אמור", "הא", "מה", "אני", "מקיים", "והקריבו", "זו", "קבלת", "הדם", "בני", "אהרן", "הכהנים", "שתהא", "בכהן", "כשר", "ובכלי", "שרת"]

def words : List String := paragraph10 ++ paragraph11
abbrev disqualifies2838 (collection : Bool) : Bool := collection

theorem textualCase  :
    ((words.drop 0).take 4 = ["גמ׳", "וקבלה", "מי", "פסלה"]) ∧
    (disqualifies2838 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["והקריבו", "זו", "קבלת", "הדם"]) ∧
    (disqualifies2838 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectionIsPresenting
