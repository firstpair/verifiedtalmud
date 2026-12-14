import VerifiedTalmud.Catalog
/-! 24a:10–11. The flags mark Rabbi Shimon’s view and the rite of collection. For the Rabbis no rite done with the left hand is valid. “Hand” is not said of collection, only of placing; so for Rabbi Shimon collection with the left is valid and placing is not. Rabbi Shimon of the mishna is written ר״ש and identified with Rabbi Shimon bar Yoḥai. -/
namespace Talmud.RabbiShimonOnCollectingWithTheLeft
open Catalog

def paragraph10 : List String := ["קיבל", "בשמאל", "פסול", "ור\"ש", "מכשיר:", "ת\"ר", "באצבע", "ולקח", "מלמד", "שלא", "תהא", "קבלה", "אלא", "בימין", "(ויקרא", "ד,", "כה)", "באצבע", "ונתן", "מלמד", "שלא", "תהא", "נתינה", "אלא", "בימין"]
def paragraph11 : List String := ["אמר", "ר\"ש", "וכי", "נאמרה", "יד", "בקבלה", "אלא", "באצבעו", "ונתן", "שלא", "תהא", "נתינה", "אלא", "בימין", "הואיל", "ולא", "נאמרה", "יד", "בקבלה", "קיבל", "בשמאל", "כשר"]

def words : List String := paragraph10 ++ paragraph11
abbrev validLeft (shimonView isCollection : Bool) := shimonView && isCollection

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 2 = ["אמר", "ר\"ש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 6 = ["מלמד", "שלא", "תהא", "קבלה", "אלא", "בימין"]) ∧
    (validLeft false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 8 = ["הואיל", "ולא", "נאמרה", "יד", "בקבלה", "קיבל", "בשמאל", "כשר"]) ∧
    (validLeft true true = true ∧ validLeft true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiShimonOnCollectingWithTheLeft
