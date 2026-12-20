import VerifiedTalmud.Catalog
/-! 21b:13. Rav Dimi sets Reish Lakish’s question to Rabbi Yoḥanan within the purse cases. Ravin brings the bulls. For Rabbi Akiva compare spending the first coin with exhausting the purse when the declaration preserves an obligation against it. Model the bull comparison by size and leave ties undecided as to identity. A unique greater value is selected whenever the sizes differ, independent of order. The purse’s reservation instead fixes only when an obligation cannot be deferred further. -/
namespace Talmud.ThePurseAndTheTwoBulls
open Catalog

def words : List String := ["כי", "אתא", "רבין", "אמר", "כיסין", "אשוורים", "רמא", "ליה", "דתנן", "האומר", "אחד", "משווריי", "הקדש", "היו", "לו", "שנים", "הגדול", "שבהן", "הקדש", "א\"ל", "סיפא", "באומר", "לא", "יפטור", "כיס", "זה", "מן", "ההקדש"]
def context21bp11 : List String := ["גמ׳", "כי", "אתא", "רב", "דימי", "אמר", "רמי", "ליה", "ר\"ל", "לר'", "יוחנן", "מ\"ש", "רישא", "ומ\"ש", "סיפא"]
def context21bp10 : List String := ["ומודה", "ר\"ע", "לחכמים", "באומר", "פרוטה", "מן", "כיס", "זה", "הקדש", "שהוא", "מוציא", "והולך", "עד", "שיוציא", "את", "כל", "הכיס"]
def context21bp9 : List String := ["נפלה", "פרוטה", "של", "הקדש", "בתוך", "כיסו", "או", "שאמר", "פרוטה", "בכיס", "זה", "הקדש", "כיון", "שהוציא", "את", "הראשונה", "מעל", "דברי", "ר\"ע", "וחכמים", "אומרים", "עד", "שיוציא", "את", "כל", "הכיס"]
def context21bp12 : List String := ["אמר", "ליה", "סיפא", "באומר", "לא", "יפטור", "כיס", "זה", "מן", "ההקדש"]


def boundary (reserve : Bool) (size : Nat) := if reserve then size else 1
def chosen (a b : Nat) := max a b

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 0).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rav-dimi» then decide ((context21bp11.drop 1).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context21bp11.drop 8).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context21bp11.drop 10).take 2 = ["יוחנן", "מ\"ש"]) else
  if p = «rabbi-akiva» then decide ((context21bp10.drop 0).take 2 = ["ומודה", "ר\"ע"]) else
  false

theorem rivalComparisons (n : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context21bp9.drop 12).take 5 = ["כיון", "שהוציא", "את", "הראשונה", "מעל"] ∧
     (context21bp10.drop 12).take 5 = ["עד", "שיוציא", "את", "כל", "הכיס"] ∧
     (context21bp12.drop 2).take 8 = ["סיפא", "באומר", "לא", "יפטור", "כיס", "זה", "מן", "ההקדש"] ∧
     (words.drop 0).take 8 = ["כי", "אתא", "רבין", "אמר", "כיסין", "אשוורים", "רמא", "ליה"] ∧
     (words.drop 20).take 8 = ["סיפא", "באומר", "לא", "יפטור", "כיס", "זה", "מן", "ההקדש"]) ∧
    (0 < n → (boundary false n ≠ boundary true n ↔ 1 < n)) := by
  refine ⟨by decide, ?_⟩
  simp [boundary] <;> omega

theorem generosity (a b : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context21bp10.drop 12).take 5 = ["עד", "שיוציא", "את", "כל", "הכיס"] ∧
     (words.drop 9).take 10 = ["האומר", "אחד", "משווריי", "הקדש", "היו", "לו", "שנים", "הגדול", "שבהן", "הקדש"]) ∧
    (chosen a b = chosen b a ∧ (chosen a b > min a b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  unfold chosen
  omega

end Talmud.ThePurseAndTheTwoBulls
