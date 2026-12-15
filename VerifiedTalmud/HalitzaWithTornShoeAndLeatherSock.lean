import VerifiedTalmud.Catalog
/-! 102b:21. Halitza is valid with a torn shoe that still covers most of the foot. The first flag is that the shoe covers most of the foot; the second that it is of leather. A sock of leather is valid, unlike the cloth sock of the mishna. -/
namespace Talmud.HalitzaWithTornShoeAndLeatherSock
open Catalog

def words : List String := ["תניא", "כוותיה", "דרבא", "חלצה", "במנעל", "הנפרם", "שחופה", "את", "רוב", "הרגל", "בסנדל", "הנפחת", "שמקבל", "את", "רוב", "הרגל", "בסנדל", "של", "שעם", "ושל", "סיב", "בקב", "הקיטע", "במוק", "בסמיכת", "הרגלים", "באנפיליא", "של", "עור", "והחולצת", "מן", "הגדול"]

abbrev validHalitza (coversMostOfFoot leather : Bool) := coversMostOfFoot && leather

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 7 = ["חלצה", "במנעל", "הנפרם", "שחופה", "את", "רוב", "הרגל"]) ∧
    (validHalitza c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 3 = ["באנפיליא", "של", "עור"]) ∧
    (validHalitza true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HalitzaWithTornShoeAndLeatherSock
