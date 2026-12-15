import VerifiedTalmud.Catalog
/-! 81a:6–7. Severity: 4 stoning, 3 burning, 2 the sword, 1 strangling. The verse lists sword, strangling and stoning, and “he shall surely die” is stoning: the most severe applies. On the first reading only idol worship of the three acts is punished by stoning. Rav Naḥman bar Yitzḥak reads all three as stoning offenses: the rebellious son, the betrothed young woman and idol worship. Rabba bar Natan, who gave the first reading, and the father of Rav Yosef bar Ḥama have no catalog entry and are not named. -/
namespace Talmud.TwoDeathsJudgedByTheSevere
open Catalog

def paragraph6 : List String := ["והוליד", "בן", "פריץ", "שופך", "דם", "בסייף", "את", "אשת", "רעהו", "טימא", "זו", "אשת", "איש", "בחנק", "ואל", "הגלולים", "נשא", "עיניו", "זו", "עבודת", "כוכבים", "בסקילה", "וכתיב", "(יחזקאל", "יח,", "יג)", "מות", "יומת", "דמיו", "בו", "יהיה", "בסקילה"]
def paragraph7 : List String := ["מתקיף", "לה", "רב", "נחמן", "בר", "יצחק", "אימא", "כולהו", "בסקילה", "והוליד", "בן", "פריץ", "שופך", "דם", "זה", "בן", "סורר", "ומורה", "דבסקילה", "אשת", "רעהו", "טמא", "זו", "נערה", "המאורסה", "דבסקילה", "ואל", "הגלולים", "נשא", "עיניו", "זו", "עבודת", "כוכבים", "דבסקילה"]

def words : List String := paragraph6 ++ paragraph7
abbrev sentence (a b : Nat) : Nat := max a b
abbrev stonedActs (p : Person) : Nat := if p = «rav-nahman-b-yitzhak» then 3 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 34).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 11 = ["שופך", "דם", "בסייף", "את", "אשת", "רעהו", "טימא", "זו", "אשת", "איש", "בחנק"]) ∧
    (sentence (sentence 2 1) 4 = 4 ∧ sentence a b ≥ a) := by
  refine ⟨by decide, ?_⟩
  unfold sentence
  omega

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 32).take 9 = ["מתקיף", "לה", "רב", "נחמן", "בר", "יצחק", "אימא", "כולהו", "בסקילה"]) ∧
    (stonedActs «rav-nahman-b-yitzhak» = 3 * 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDeathsJudgedByTheSevere
