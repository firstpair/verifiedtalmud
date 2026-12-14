import VerifiedTalmud.Catalog
/-! 61a:6–7. He had betrothed the widow before his appointment, and she was not a woman tied to him only by the levirate bond. The verse says “a wife”, which the teaching reads as excluding a levirate widow. -/
namespace Talmud.WidowBetrothedBeforeHighPriesthood
open Catalog

def paragraph6 : List String := ["מתני׳", "אירס", "את", "האלמנה", "ונתמנה", "להיות", "כהן", "גדול", "יכנוס", "ומעשה", "ביהושע", "בן", "גמלא", "שקדש", "את", "מרתא", "בת", "ביתוס", "ומנהו", "המלך", "להיות", "כה\"ג", "וכנסה", "שומרת", "יבם", "שנפלה", "לפני", "כהן", "הדיוט", "ונתמנה", "להיות", "כה\"ג", "אע\"פ", "שעשה", "בה", "מאמר", "הרי", "זה", "לא", "יכנוס:"]
def paragraph7 : List String := ["גמ׳", "ת\"ר", "מנין", "שאם", "אירס", "את", "האלמנה", "ונתמנה", "להיות", "כהן", "גדול", "שיכנוס", "ת\"ל", "(ויקרא", "כא,", "יד)", "יקח", "אשה", "א\"ה", "שומרת", "יבם", "נמי", "אשה", "ולא", "יבמה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayMarry (betrothedHer leviratebondOnly : Bool) := betrothedHer && !leviratebondOnly

def inPassage (p : Person) : Bool :=
  if p = «yehoshua-b-gamla» then decide ((words.drop 10).take 3 = ["ביהושע", "בן", "גמלא"]) else
  if p = «marta-the-daughter-of-boethus» then decide ((words.drop 15).take 3 = ["מרתא", "בת", "ביתוס"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «yehoshua-b-gamla» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     (words.drop 9).take 9 = ["ומעשה", "ביהושע", "בן", "גמלא", "שקדש", "את", "מרתא", "בת", "ביתוס"]) ∧
    (mayMarry b false = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «yehoshua-b-gamla» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     (words.drop 42).take 10 = ["מנין", "שאם", "אירס", "את", "האלמנה", "ונתמנה", "להיות", "כהן", "גדול", "שיכנוס"]) ∧
    (mayMarry b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WidowBetrothedBeforeHighPriesthood
