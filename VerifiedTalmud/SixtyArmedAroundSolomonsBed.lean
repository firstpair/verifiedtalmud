import VerifiedTalmud.Catalog
/-! 7b:1. The number is the guards counted and the flag marks that all hold swords. Sixty mighty men surround Solomon’s bed, all holding swords; the verse is applied to judges, who must feel a sword at their side. The flags mark night and Gehinnom. The fear in the nights is the fear of Gehinnom, which is likened to night; the verse names no other fear. -/
namespace Talmud.SixtyArmedAroundSolomonsBed
open Catalog

def words : List String := ["שנאמר", "(שיר", "השירים", "ג,", "ז)", "הנה", "מטתו", "שלשלמה", "ששים", "גבורים", "סביב", "לה", "מגבורי", "ישראל", "כולם", "אחוזי", "חרב", "מלומדי", "מלחמה", "איש", "חרבו", "על", "יריכו", "מפחד", "בלילות", "מפחדה", "של", "גיהנם", "שדומה", "ללילה"]

abbrev armed (count : Nat) (allArmed : Bool) : Nat := if allArmed then count else 0
abbrev fearOf (atNight gehinnom : Bool) : Bool := atNight && gehinnom

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 7).take 1 = ["שלשלמה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «king-solomon» = true ∧
     (words.drop 8).take 4 = ["ששים", "גבורים", "סביב", "לה"]) ∧
    (armed 60 true = 60 ∧ armed n false = 0) := by
  refine ⟨by decide, ?_⟩
  simp [armed]

theorem consequence (n : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 25).take 5 = ["מפחדה", "של", "גיהנם", "שדומה", "ללילה"]) ∧
    (fearOf true true = true ∧ fearOf n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SixtyArmedAroundSolomonsBed
