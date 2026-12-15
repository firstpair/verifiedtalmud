import VerifiedTalmud.Catalog
/-! 60b:7–8. Either sanctity persists and even the firstborn may be eaten now, or it does not and the firstborn too should be in question. The first flag is that the first sanctity persists; the second that the blood was sprinkled before the destruction. Rabbi Yishmael holds the sanctity lapsed; the case is a firstborn whose blood was sprinkled before the destruction while its meat remained. The first flag is that the first sanctity persists; the second that the blood was sprinkled before the destruction. -/
namespace Talmud.MeatLeftAfterTheDestruction
open Catalog

def paragraph7 : List String := ["מאי", "קסבר", "אי", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "אפילו", "בכור", "נמי", "ואי", "קסבר", "לא", "קידשה", "לעתיד", "לבא", "אפילו", "בכור", "נמי", "תיבעי"]
def paragraph8 : List String := ["אמר", "רבינא", "לעולם", "קסבר", "לא", "קידשה", "והכא", "במאי", "עסקינן", "בבכור", "שנזרק", "דמו", "קודם", "חורבן", "הבית", "וחרב", "הבית", "ועדיין", "בשרו", "קיים"]

def words : List String := paragraph7 ++ paragraph8
abbrev eatNow (sanctityPersists bloodBeforeDestruction : Bool) : Bool := sanctityPersists || bloodBeforeDestruction

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 25).take 1 = ["רבינא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 12 = ["אי", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "אפילו", "בכור", "נמי"]) ∧
    (eatNow true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 33).take 6 = ["בבכור", "שנזרק", "דמו", "קודם", "חורבן", "הבית"]) ∧
    (eatNow false true = true ∧ eatNow false false = false ∧ eatNow p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MeatLeftAfterTheDestruction
