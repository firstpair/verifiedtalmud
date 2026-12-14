import VerifiedTalmud.Catalog
/-! 4a:1–2. The first flag says the wedding feast was already prepared, the second that the dead is the groom’s father or the bride’s mother. The wedding proceeds, then seven days of feasting, then seven days of mourning. Not then: only for those parents is there no one else to make the preparations again. -/
namespace Talmud.WeddingBeforeMourning
open Catalog

def paragraph1 : List String := ["ובועל", "בעילת", "מצוה", "ופורש", "ונוהג", "שבעת", "ימי", "המשתה", "ואחר", "כך", "נוהג", "שבעת", "ימי", "אבילות", "וכל", "אותן", "הימים", "הוא", "ישן", "בין", "האנשים", "והיא", "ישנה", "בין", "הנשים", "ואין", "מונעין", "תכשיטין", "מן", "הכלה", "כל", "שלשים", "יום"]
def paragraph2 : List String := ["ודוקא", "אביו", "של", "חתן", "או", "אמה", "של", "כלה", "דליכא", "איניש", "דטרח", "להו", "אבל", "איפכא", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev weddingFirst (preparationsMade parentOfCouple : Bool) : Bool := preparationsMade && parentOfCouple

theorem textualCase (x : Bool) :
    ((words.drop 4).take 10 = ["ונוהג", "שבעת", "ימי", "המשתה", "ואחר", "כך", "נוהג", "שבעת", "ימי", "אבילות"]) ∧
    (weddingFirst true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (p : Bool) :
    ((words.drop 45).take 3 = ["אבל", "איפכא", "לא"]) ∧
    (weddingFirst p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WeddingBeforeMourning
