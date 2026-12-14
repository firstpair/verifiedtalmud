import VerifiedTalmud.Catalog
/-! 8a:9–12. No: “its animals” excludes them; flags: firstborn or tithe, blemished. ר"ש here is taken as Rabbi Shimon bar Yoḥai. Only what is eaten as the city’s own animals, so ordinary animals are destroyed whether blemished or not. -/
namespace Talmud.FirstbornInTheIdolatrousCity
open Catalog

def paragraph9 : List String := ["מיתיבי", "ר\"ש", "אומר", "(דברים", "יג,", "טז)", "בהמתה", "פרט", "לבהמת", "בכור", "ומעשר", "שבה", "שללה", "פרט", "לכסף", "מעשר", "שני", "שבה"]
def paragraph10 : List String := ["במאי", "עסקינן", "אילימא", "בזמן", "הזה", "מי", "איכא", "עיר", "הנדחת", "והתנן", "אין", "עושין", "עיר", "הנדחת", "אלא", "בב\"ד", "של", "שבעים", "ואחד", "אלא", "פשיטא", "בזמן", "שבית", "המקדש", "קיים"]
def paragraph11 : List String := ["ובמאי", "אי", "נימא", "בבעל", "מום", "היינו", "בהמתה", "אלא", "פשיטא", "בתם", "ואי", "אמרת", "בשלמא", "אית", "ליה", "זכייה", "בגוויה", "שפיר", "אלא", "אי", "אמרת", "לית", "ליה", "למה", "לי", "מבהמה", "תיפוק", "ליה", "משללה", "ולא", "שלל", "שמים"]
def paragraph12 : List String := ["לעולם", "בבעל", "מום", "ודקא", "קשיא", "לך", "היינו", "בהמתה", "מי", "שנאכל", "בתורת", "בהמתה", "יצאו", "בכור", "ומעשר", "שאינו", "בכלל", "בהמתה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev destroyed (firstbornOrTithe blemished : Bool) : Bool := !firstbornOrTithe

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["מיתיבי", "ר\"ש", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 6 = ["בהמתה", "פרט", "לבהמת", "בכור", "ומעשר", "שבה"]) ∧
    (destroyed true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 83).take 4 = ["מי", "שנאכל", "בתורת", "בהמתה"]) ∧
    (destroyed false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstbornInTheIdolatrousCity
