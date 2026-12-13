import VerifiedTalmud.Catalog
/-! 3a:13. The two-word expression occurs three times. The end of the verse and the beginning of the comment are consecutive copies. The contrast naming Isaac and Jacob follows the second occurrence. The return to Abraham immediately follows the contrasting clause and its introductory particle. -/
namespace Talmud.RavaAndTheRepetitionOfTheGodOfAbraham
open Catalog

def words : List String := ["דרש", "רבא", "מאי", "דכתיב", "מה", "יפו", "פעמיך", "בנעלים", "בת", "נדיב", "כמה", "נאין", "רגליהן", "של", "ישראל", "בשעה", "שעולין", "לרגל", "בת", "נדיב", "בתו", "של", "אברהם", "אבינו", "שנקרא", "נדיב", "שנאמר", "(תהלים", "מז,", "י)", "נדיבי", "עמים", "נאספו", "עם", "אלהי", "אברהם", "אלהי", "אברהם", "ולא", "אלהי", "יצחק", "ויעקב", "אלא", "אלהי", "אברהם", "שהיה", "תחילה", "לגרים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 34).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abraham» then decide ((words.drop 22).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 40).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 41).take 1 = ["ויעקב"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 18).take 6 = ["בת", "נדיב", "בתו", "של", "אברהם", "אבינו"] ∧
     (words.drop 33).take 3 = ["עם", "אלהי", "אברהם"] ∧
     (words.drop 45).take 3 = ["שהיה", "תחילה", "לגרים"]) ∧
    (hits.length = 3 ∧ hits[1]? = some (hits.headD 0 + 2)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 38).take 4 = ["ולא", "אלהי", "יצחק", "ויעקב"] ∧
     (words.drop 42).take 3 = ["אלא", "אלהי", "אברהם"]) ∧
    (hits.headD 0 + 4 = 38 ∧ 38 + 5 = hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndTheRepetitionOfTheGodOfAbraham
