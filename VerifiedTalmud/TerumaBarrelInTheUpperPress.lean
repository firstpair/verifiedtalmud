import VerifiedTalmud.Catalog
/-! 48a:19–20. If one can save a quarter log of the teruma in purity, he must save it. The first flag is that one can save it in purity; the second that both agree. Rabbi Eliezer gives his ruling; the two disputants are Rabbi Eliezer and Rabbi Yehoshua. -/
namespace Talmud.TerumaBarrelInTheUpperPress
open Catalog

def paragraph19 : List String := ["ובתרתי", "מילי", "לא", "אמר", "והתנן", "חבית", "של", "תרומה", "שנשברה", "בגת", "העליונה", "ובתחתונה", "חולין", "טמאין", "מודה", "רבי", "אליעזר", "ור'", "יהושע", "שאם", "יכול", "להציל", "ממנה", "רביעית", "בטהרה", "יציל"]
def paragraph20 : List String := ["ואם", "לאו", "ר'", "אליעזר", "אומר"]

def words : List String := paragraph19 ++ paragraph20
abbrev saveQuarterLog (canSavePurely : Bool) (agree : Bool) : Bool := canSavePurely && agree
abbrev disputants : List Person := [«rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 2 = ["ור'", "יהושע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 7 = ["שאם", "יכול", "להציל", "ממנה", "רביעית", "בטהרה", "יציל"]) ∧
    (saveQuarterLog true true = true ∧ saveQuarterLog false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 5 = ["ואם", "לאו", "ר'", "אליעזר", "אומר"]) ∧
    (disputants = [«rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»] ∧ saveQuarterLog true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaBarrelInTheUpperPress
