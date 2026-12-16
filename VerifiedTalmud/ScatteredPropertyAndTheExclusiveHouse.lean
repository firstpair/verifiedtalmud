import VerifiedTalmud.Catalog
/-! 16a:11–12. The owner gathers wealth that belongs to others. The priest scatters the owner’s wealth in turn. The owner in the verse becomes one who reserves his house exclusively for himself. The possessive word moves to the end of the gloss. -/
namespace Talmud.ScatteredPropertyAndTheExclusiveHouse
open Catalog

def paragraph11 : List String := ["ועל", "הגזל", "דכתיב", "(ויקרא", "יד,", "לו)", "וצוה", "הכהן", "ופנו", "את", "הבית", "תנא", "הוא", "כונס", "ממון", "שאינו", "שלו", "יבא", "הכהן", "ויפזר", "ממונו"]
def paragraph12 : List String := ["ועל", "צרות", "העין", "דכתיב", "(ויקרא", "יד,", "לה)", "ובא", "אשר", "לו", "הבית", "[וגו']", "ותנא", "דבי", "ר'", "ישמעאל", "מי", "שמיוחד", "ביתו", "לו"]

def words : List String := paragraph11 ++ paragraph12
abbrev gathering135 := paragraph11.drop 12
abbrev exclusive135 := paragraph12.drop 16

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 35).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 5 = ["וצוה", "הכהן", "ופנו", "את", "הבית"] ∧
     (words.drop 12).take 5 = ["הוא", "כונס", "ממון", "שאינו", "שלו"]) ∧
    (gathering135.take 5 = ["הוא","כונס","ממון","שאינו","שלו"] ∧ gathering135.drop 5 = ["יבא","הכהן","ויפזר","ממונו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 4 = ["ובא", "אשר", "לו", "הבית"] ∧
     (words.drop 33).take 8 = ["ותנא", "דבי", "ר'", "ישמעאל", "מי", "שמיוחד", "ביתו", "לו"]) ∧
    ((paragraph12.drop 9).take 2 = ["לו","הבית"] ∧ exclusive135 = ["מי","שמיוחד","ביתו","לו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScatteredPropertyAndTheExclusiveHouse
