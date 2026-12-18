import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25a:16–17. Four items are read without translation: Reuben, the second calf account, the priestly blessing, and David and Amnon. Two are read and translated. A true flag selects Rabbi Yehuda. Rabbi Eliezer’s separate restriction is not modeled. -/
namespace Talmud.ReadNotTranslated
open Catalog

def paragraph16 : List String := ["מתני׳", "מעשה", "ראובן", "נקרא", "ולא", "מתרגם", "מעשה", "תמר", "נקרא", "ומתרגם", "מעשה", "עגל", "הראשון", "נקרא", "ומתרגם", "והשני", "נקרא", "ולא", "מתרגם", "ברכת", "כהנים", "מעשה", "דוד", "ואמנון", "נקראין", "ולא", "מתרגמין"]
def paragraph17 : List String := ["אין", "מפטירין", "במרכבה", "ורבי", "יהודה", "מתיר", "ר'", "אליעזר", "אומר", "אין", "מפטירין", "(יחזקאל", "טז,", "ב)", "בהודע", "את", "ירושלם:"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayConclude (yehuda : Bool) := yehuda

def inPassage (p : Person) : Bool :=
  if p = «reuben» then decide ((words.drop 2).take 1 = ["ראובן"]) else
  if p = «king-david» then decide ((words.drop 22).take 1 = ["דוד"]) else
  if p = «amnon» then decide ((words.drop 23).take 1 = ["ואמנון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 3 = ["ורבי", "יהודה", "מתיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 34).take 2 = ["אליעזר", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «tamar» then decide ((paragraph16.drop 7).take 1 = ["תמר"]) else
  if p = «ezekiel» then decide ((paragraph17.drop 11).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (n t : Nat) :
    (participant «tamar» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «reuben» = true ∧
     inPassage «king-david» = true ∧
     inPassage «amnon» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 5 = ["מעשה", "ראובן", "נקרא", "ולא", "מתרגם"] ∧
     (words.drop 21).take 6 = ["מעשה", "דוד", "ואמנון", "נקראין", "ולא", "מתרגמין"]) ∧
    (n = 4 → t = 2 → n + t = 6 ∧ t < n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (participant «tamar» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «reuben» = true ∧
     inPassage «king-david» = true ∧
     inPassage «amnon» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 6 = ["אין", "מפטירין", "במרכבה", "ורבי", "יהודה", "מתיר"]) ∧
    (mayConclude a ≠ mayConclude b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ReadNotTranslated
