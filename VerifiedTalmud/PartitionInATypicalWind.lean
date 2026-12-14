import VerifiedTalmud.Catalog
/-! 24b:10–12. The first flag marks a partition that cannot stand in a typical wind, the second that it was reinforced. Such a partition, unreinforced, is not a partition. The flags are as above. The mishna speaks of stiff trees, and their foliage was woven with palm leaves and bay so that it does not sway. -/
namespace Talmud.PartitionInATypicalWind
open Catalog

def paragraph10 : List String := ["גמ׳", "אמר", "רב", "אחא", "בר", "יעקב", "כל", "מחיצה", "שאינה", "יכולה", "לעמוד", "ברוח", "מצויה", "אינה", "מחיצה"]
def paragraph11 : List String := ["תנן", "העושה", "סוכתו", "בין", "האילנות", "והאילנות", "דפנות", "לה", "כשרה", "והא", "קאזיל", "ואתי", "הכא", "במאי", "עסקינן", "בקשין"]
def paragraph12 : List String := ["והאיכא", "נופו", "דעביד", "ליה", "בהוצא", "ודפנא", "אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "ניגזר", "דלמא", "אתי", "לאשתמושי", "באילן", "קמ\"ל"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev validPartition (sways reinforced : Bool) := !sways || reinforced

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 3).take 4 = ["אחא", "בר", "יעקב", "כל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 6).take 9 = ["כל", "מחיצה", "שאינה", "יכולה", "לעמוד", "ברוח", "מצויה", "אינה", "מחיצה"]) ∧
    (validPartition true false = false ∧ validPartition false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 31).take 6 = ["והאיכא", "נופו", "דעביד", "ליה", "בהוצא", "ודפנא"]) ∧
    (validPartition true true = true ∧ (validPartition true r = true → r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PartitionInATypicalWind
