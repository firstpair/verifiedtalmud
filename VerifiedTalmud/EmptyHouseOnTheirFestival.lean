import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:11–13. It was their festival and all went to their house of idol worship, so however many the household (second input), none was inside. Joseph is among the brothers whose names will be written (first flag); his name stays there only if he resists (second flag). In the first paragraph Rabbi Yoḥanan speaks and Rav and Shmuel dispute the phrase “to do his work”. -/
namespace Talmud.EmptyHouseOnTheirFestival
open Catalog

def paragraph11 : List String := ["יוסף", "מאי", "היא", "דכתיב", "(בראשית", "לט,", "יא)", "ויהי", "כהיום", "הזה", "ויבא", "הביתה", "לעשות", "מלאכתו", "א\"ר", "יוחנן", "מלמד", "ששניהם", "לדבר", "עבירה", "נתכוונו", "ויבא", "הביתה", "לעשות", "מלאכתו", "רב", "ושמואל", "חד", "אמר", "לעשות", "מלאכתו", "ממש", "וחד", "אמר", "לעשות", "צרכיו", "נכנס"]
def paragraph12 : List String := ["ואין", "איש", "מאנשי", "הבית", "וגו'", "אפשר", "בית", "גדול", "כביתו", "של", "אותו", "רשע", "לא", "היה", "בו", "איש", "תנא", "דבי", "ר'", "ישמעאל", "אותו", "היום", "יום", "חגם", "היה", "והלכו", "כולן", "לבית", "עבודת", "כוכבים", "שלהם", "והיא", "אמרה", "להן", "חולה", "היא", "אמרה", "אין", "לי", "יום", "שניזקק", "לי", "יוסף", "כיום", "הזה"]
def paragraph13 : List String := ["(בראשית", "לט,", "יב)", "ותתפשהו", "בבגדו", "לאמר", "וגו'", "באותה", "שעה", "באתה", "דיוקנו", "של", "אביו", "ונראתה", "לו", "בחלון", "אמר", "לו", "יוסף", "עתידין", "אחיך", "שיכתבו", "על", "אבני", "אפוד", "ואתה", "ביניהם", "רצונך", "שימחה", "שמך", "מביניהם", "ותקרא", "רועה", "זונות", "דכתיב", "(משלי", "כט,", "ג)", "ורועה", "זונות", "יאבד", "הון"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev menInHouse (festivalDay : Bool) (household : Nat) : Nat := if festivalDay then 0 else household
abbrev nameOnEphod (brotherOfTribes resisted : Bool) := brotherOfTribes && resisted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 3 = ["א\"ר", "יוחנן", "מלמד"]) else
  if p = «rav» then decide ((words.drop 25).take 3 = ["רב", "ושמואל", "חד"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 3 = ["ושמואל", "חד", "אמר"]) else
  if p = «joseph» then decide ((words.drop 98).take 3 = ["אמר", "לו", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph12.drop 17).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase (n : Nat) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 57).take 11 = ["אותו", "היום", "יום", "חגם", "היה", "והלכו", "כולן", "לבית", "עבודת", "כוכבים", "שלהם"]) ∧
    (menInHouse true n = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (r : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 101).take 8 = ["עתידין", "אחיך", "שיכתבו", "על", "אבני", "אפוד", "ואתה", "ביניהם"]) ∧
    (nameOnEphod true r = r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EmptyHouseOnTheirFestival
