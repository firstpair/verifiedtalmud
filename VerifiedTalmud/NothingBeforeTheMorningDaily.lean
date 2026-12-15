import VerifiedTalmud.Catalog
/-! 49a:24–25. The baraita derives that nothing is sacrificed before the morning daily offering. The first flag marks a daily offering already brought, the second an offering that is itself the daily; before the daily, only the daily itself may be offered. Rava reads the definite article as the first burnt offering of the day, the daily offering; once it is brought, the additional offerings may follow. -/
namespace Talmud.NothingBeforeTheMorningDaily
open Catalog

def paragraph24 : List String := ["היכי", "דמי", "אילימא", "דאית", "ליה", "ולקדם", "והתניא", "מנין", "שלא", "יהא", "דבר", "קודם", "לתמיד", "של", "שחר", "ת\"ל", "(ויקרא", "ו,", "ה)", "וערך", "עליה", "העולה"]
def paragraph25 : List String := ["ואמר", "רבא", "העולה", "עולה", "ראשונה"]

def words : List String := paragraph24 ++ paragraph25
abbrev mayOffer (dailyDone isDaily : Bool) : Bool := dailyDone || isDaily

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["שלא", "יהא", "דבר", "קודם", "לתמיד", "של", "שחר"]) ∧
    (mayOffer false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 24).take 3 = ["העולה", "עולה", "ראשונה"]) ∧
    (mayOffer true false = true ∧ mayOffer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NothingBeforeTheMorningDaily
