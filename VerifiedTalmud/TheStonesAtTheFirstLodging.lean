import VerifiedTalmud.Catalog
/-! 36a:5–7. The stones carry the teaching in seventy languages. The account specifies Gilgal where the first citation from Joshua says lodging place. Number the first night one and count stones newly deposited by this command. The time restriction applies to all twelve. -/
namespace Talmud.TheStonesAtTheFirstLodging
open Catalog

def paragraph5 : List String := ["ואחר", "כך", "הביאו", "את", "האבנים", "ובנו", "את", "המזבח", "וסדוהו", "בסיד", "וכתבו", "עליהם", "את", "כל", "דברי", "התורה", "בשבעים", "לשון", "שנאמר", "(דברים", "כז,", "ח)", "באר", "היטב"]
def paragraph6 : List String := ["והעלו", "עולות", "ושלמים", "ואכלו", "ושתו", "ושמחו", "וברכו", "וקללו", "וקיפלו", "את", "האבנים", "ובאו", "ולנו", "בגלגל", "שנאמר", "(יהושע", "ד,", "ג)", "והעברתם", "אותם", "עמכם", "והנחתם", "אותם", "במלון"]
def paragraph7 : List String := ["יכול", "בכל", "מלון", "ומלון", "ת\"ל", "אשר", "תלינו", "בו", "הלילה", "וכתיב", "(יהושע", "ד,", "כ)", "ואת", "שתים", "עשרה", "האבנים", "האלה", "אשר", "לקחו", "וגו'"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev deposit120 (night : Nat) := if night = 1 then 12 else 0

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 39).take 1 = ["(יהושע"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     (words.drop 10).take 8 = ["וכתבו", "עליהם", "את", "כל", "דברי", "התורה", "בשבעים", "לשון"] ∧
     (words.drop 35).take 3 = ["ובאו", "ולנו", "בגלגל"] ∧
     (words.drop 45).take 3 = ["והנחתם", "אותם", "במלון"]) ∧
    (paragraph5[16]? = some "בשבעים" ∧ paragraph6[13]? = some "בגלגל" ∧ paragraph6.getLast? = some "במלון") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 48).take 4 = ["יכול", "בכל", "מלון", "ומלון"] ∧
     (words.drop 53).take 4 = ["אשר", "תלינו", "בו", "הלילה"] ∧
     (words.drop 61).take 5 = ["ואת", "שתים", "עשרה", "האבנים", "האלה"]) ∧
    (deposit120 1 = 12 ∧ (1 < n → deposit120 n = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [deposit120]; omega

end Talmud.TheStonesAtTheFirstLodging
