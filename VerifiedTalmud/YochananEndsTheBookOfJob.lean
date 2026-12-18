import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17a:6–7. The flags mark that a person grew up in Torah and that he left the world with a good name. Rabbi Yoḥanan praises the one with both, and cites Solomon: a good name is better than oil. The flags mark that the person studies with all his heart and that he guards his mouth from sin. Rabbi Meir’s saying joins these conditions to the promise; both are required here. -/
namespace Talmud.YochananEndsTheBookOfJob
open Catalog

def paragraph6 : List String := ["ר'", "יוחנן", "כי", "הוה", "מסיים", "ספרא", "דאיוב", "אמר", "הכי", "סוף", "אדם", "למות", "וסוף", "בהמה", "לשחיטה", "והכל", "למיתה", "הם", "עומדים", "אשרי", "מי", "שגדל", "בתורה", "ועמלו", "בתורה", "ועושה", "נחת", "רוח", "ליוצרו", "וגדל", "בשם", "טוב", "ונפטר", "בשם", "טוב", "מן", "העולם", "ועליו", "אמר", "שלמה", "(קהלת", "ז,", "א)", "טוב", "שם", "משמן", "טוב", "ויום", "המות", "מיום", "הולדו."]
def paragraph7 : List String := ["מרגלא", "בפומיה", "דר\"מ", "גמור", "בכל", "לבבך", "ובכל", "נפשך", "לדעת", "את", "דרכי", "ולשקוד", "על", "דלתי", "תורתי", "נצור", "תורתי", "בלבך", "ונגד", "עיניך", "תהיה", "יראתי", "שמור", "פיך", "מכל", "חטא", "וטהר", "וקדש", "עצמך", "מכל", "אשמה", "ועון", "ואני", "אהיה", "עמך", "בכל", "מקום."]

def words : List String := paragraph6 ++ paragraph7
abbrev happyEnd (grewInTorah leftGoodName : Bool) : Bool := grewInTorah && leftGoodName
abbrev withYouEverywhere (studies guardsMouth : Bool) : Bool := studies && guardsMouth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «king-solomon» then decide ((words.drop 39).take 1 = ["שלמה"]) else
  if p = «rabbi-meir» then decide ((words.drop 53).take 1 = ["דר\"מ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph6.drop 6).take 1 = ["דאיוב"]) else
  false

theorem textualCase (g n : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 6 = ["אשרי", "מי", "שגדל", "בתורה", "ועמלו", "בתורה"]) ∧
    (happyEnd g n = true ↔ g = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases n <;> decide

theorem consequence (s g : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 83).take 4 = ["ואני", "אהיה", "עמך", "בכל"]) ∧
    (withYouEverywhere s g = true ↔ s = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.YochananEndsTheBookOfJob
