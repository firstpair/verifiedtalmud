import VerifiedTalmud.Catalog
/-! 46a:5–10. Compare the heifer of the unsolved killing with an age-limited sacred offering. Hold age acceptable. The exclusions block transfer of the blemish and labor tests in opposite directions. A narrow exemption would require permitted work before dedication. The two further teachings address independent restrictions. The test concerns fitness of the offering alone. -/
namespace Talmud.WhyTheLaborExclusionIsRepeated
open Catalog

def paragraph5 : List String := ["עגלה", "נמי", "תיתי", "עול", "עול", "מפרה", "הא", "מיעט", "רחמנא", "בה"]
def paragraph6 : List String := ["בעגלה", "נמי", "כתיב", "בה", "ההוא", "מיבעי", "ליה", "למעוטי", "קדשים", "דלא", "פסלה", "בהו", "עבודה", "סלקא", "דעתך", "אמינא", "ליתי", "בק\"ו", "מעגלה", "ומה", "עגלה", "שאין", "מום", "פוסל", "בה", "עבודה", "פוסלת", "בה", "קדשים", "שמום", "פוסלת", "בהן", "אינו", "דין", "שעבודה", "פוסלת", "בהן"]
def paragraph7 : List String := ["איכא", "למיפרך", "מה", "לעגלה", "שכן", "שנים", "פוסלות", "בה", "אטו", "קדשים", "מי", "ליכא", "דפסלי", "בהו", "שנים", "כי", "איצטריך", "קרא", "להנך", "קדשים", "דפסלה", "בהו", "שנים"]
def paragraph8 : List String := ["וקדשים", "דלא", "פסלה", "בהו", "עבודה", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "כב,", "כב)", "עורת", "או", "שבור", "או", "חרוץ", "או", "יבלת", "או", "גרב", "או", "ילפת", "לא", "תקריבו", "אלה", "לה'", "אלה", "אי", "אתה", "מקריב", "אבל", "אתה", "מקריב", "קדשים", "שנעבדה", "בהן", "עבודה", "איצטריך", "סד\"א", "ה\"מ", "היכא", "דעבד", "בהן", "עבודת", "היתר", "אבל", "עבודת", "איסור", "אימא", "ליתסרו", "צריכא"]
def paragraph9 : List String := ["והא", "נמי", "מהכא", "נפקא", "(ויקרא", "כב,", "כה)", "ומיד", "בן", "נכר", "לא", "תקריבו", "את", "לחם", "אלהיכם", "מכל", "אלה", "אלה", "אי", "אתה", "מקריב", "אבל", "אתה", "מקריב", "קדשים", "שנעבדה", "בהן", "עבודה"]
def paragraph10 : List String := ["איצטריך", "ס\"ד", "אמינא", "הני", "מילי", "היכא", "דעבד", "בהן", "כשהן", "חולין", "אבל", "עבד", "בהן", "כשהן", "קדשים", "אימא", "ליתסרו", "צריכא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev defects1413 (offering blemish labor : Bool) := if offering then blemish else labor
abbrev narrow1413 (forbidden dedicated : Bool) := !forbidden && !dedicated

theorem textualCase (b l : Bool) :
    ((words.drop 6).take 4 = ["הא", "מיעט", "רחמנא", "בה"] ∧
     (words.drop 17).take 6 = ["למעוטי", "קדשים", "דלא", "פסלה", "בהו", "עבודה"] ∧
     (words.drop 62).take 8 = ["כי", "איצטריך", "קרא", "להנך", "קדשים", "דפסלה", "בהו", "שנים"]) ∧
    (defects1413 true b l ≠ defects1413 false b l ↔ b ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

theorem consequence  :
    ((words.drop 116).take 6 = ["אבל", "עבודת", "איסור", "אימא", "ליתסרו", "צריכא"] ∧
     (words.drop 143).take 7 = ["אבל", "אתה", "מקריב", "קדשים", "שנעבדה", "בהן", "עבודה"] ∧
     (words.drop 160).take 8 = ["אבל", "עבד", "בהן", "כשהן", "קדשים", "אימא", "ליתסרו", "צריכא"]) ∧
    (narrow1413 false false = true ∧ narrow1413 true false = false ∧ narrow1413 false true = false ∧ narrow1413 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTheLaborExclusionIsRepeated
