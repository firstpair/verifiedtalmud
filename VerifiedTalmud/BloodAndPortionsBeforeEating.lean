import VerifiedTalmud.Catalog
/-! 77b:6–7. False for the first flag selects the portions. Assume no other obstacle to eating. Test Yehoshua’s inference. Eliezer allows the same result to be written explicitly. -/
namespace Talmud.BloodAndPortionsBeforeEating
open Catalog

def paragraph6 : List String := ["ור'", "יהושע", "אין", "הבשר", "מותר", "באכילה", "עד", "שיזרק", "הדם", "קל", "וחומר", "הוא", "ומה", "אימורין", "דכי", "ליתנהו", "לא", "מעכבי", "כי", "איתנהו", "מעכבי", "דם", "דכי", "ליתיה", "מעכב", "כי", "איתיה", "לא", "כל", "שכן", "דמעכב"]
def paragraph7 : List String := ["ורבי", "אליעזר", "מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא", "ור'", "יהושע", "כל", "היכא", "דאיכא", "למדרש", "דרשינן"]

def words : List String := paragraph6 ++ paragraph7
abbrev blocked (blood presentPart offered : Bool) := !offered && (blood || presentPart)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["ור'", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 9 = ["ור'", "יהושע", "אין", "הבשר", "מותר", "באכילה", "עד", "שיזרק", "הדם"] ∧
     (words.drop 13).take 8 = ["אימורין", "דכי", "ליתנהו", "לא", "מעכבי", "כי", "איתנהו", "מעכבי"]) ∧
    (blocked false p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 10 = ["דם", "דכי", "ליתיה", "מעכב", "כי", "איתיה", "לא", "כל", "שכן", "דמעכב"] ∧
     (words.drop 31).take 10 = ["ורבי", "אליעזר", "מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]) ∧
    (blocked true p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BloodAndPortionsBeforeEating
