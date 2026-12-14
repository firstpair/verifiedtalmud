import VerifiedTalmud.Catalog
/-! 58b:10–11. The number counts animals taken in one act; the anonymous baraita requires each tithe animal to be the tenth counted. He follows Abba Elazar ben Gomel, who compares tithe to great teruma, which may be separated by estimate. Abba Elazar ben Gomel has no catalog entry. -/
namespace Talmud.TenTakenAtOnceAsTithe
open Catalog

def paragraph10 : List String := ["ואין", "לי", "אלא", "שקרא", "שמו", "עשירי", "לא", "קרא", "שמו", "עשירי", "מנין", "ת\"ל", "(ויקרא", "כז,", "ט)", "יהיה", "קדש", "מכל", "מקום", "יכול", "היו", "לו", "מאה", "ונטל", "עשרה", "עשרה", "ונטל", "אחד", "יכול", "יהיו", "מעושרין", "ת\"ל", "עשירי", "ואין", "זה", "עשירי", "ר'", "יוסי", "בר'", "יהודה", "אומר", "מעשר"]
def paragraph11 : List String := ["מאי", "טעמיה", "דר'", "יוסי", "בר'", "יהודה", "סבר", "ליה", "כאבא", "אלעזר", "בן", "גומל", "דתניא", "אבא", "אלעזר", "בן", "גומל", "אומר", "(במדבר", "יח,", "כז)", "ונחשב", "לכם", "תרומתכם", "בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומה", "גדולה", "ואחת", "תרומת", "מעשר"]

def words : List String := paragraph10 ++ paragraph11
abbrev isTithe (yose : Bool) (takenAtOnce : Nat) : Bool := yose || takenAtOnce == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 37).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 32).take 4 = ["עשירי", "ואין", "זה", "עשירי"]) ∧
    (isTithe false 10 = false ∧ isTithe false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 66).take 4 = ["בשתי", "תרומות", "הכתוב", "מדבר"]) ∧
    (isTithe true 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenTakenAtOnceAsTithe
