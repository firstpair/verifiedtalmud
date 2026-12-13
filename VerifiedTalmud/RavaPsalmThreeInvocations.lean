import VerifiedTalmud.Catalog
/-! 49b:6. The two-word phrase naming Abraham occurs three times. Its final occurrence follows the contrasting names. The citation runs straight into the repetition. The first four words from the first match consist of the same two words twice, after removal of points and punctuation. -/
namespace Talmud.RavaPsalmThreeInvocations
open Catalog

def words : List String := ["דרש", "רבא", "מאי", "דכתיב", "(שיר", "השירים", "ז,", "ב)", "מה", "יפו", "פעמיך", "בנעלים", "בת", "נדיב", "מה", "יפו", "פעמותיהן", "של", "ישראל", "בשעה", "שעולין", "לרגל", "בת", "נדיב", "בתו", "של", "אברהם", "אבינו", "שנקרא", "נדיב", "שנא'", "(תהלים", "מז,", "י)", "נדיבי", "עמים", "נאספו", "עם", "אלהי", "אברהם", "אלהי", "אברהם", "ולא", "אלהי", "יצחק", "ויעקב", "אלא", "אלהי", "אברהם", "שהיה", "תחילה", "לגרים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 38).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abraham» then decide ((words.drop 26).take 2 = ["אברהם", "אבינו"]) else
  if p = «isaac» then decide ((words.drop 44).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 45).take 1 = ["ויעקב"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 37).take 3 = ["עם", "אלהי", "אברהם"] ∧
     (words.drop 50).take 2 = ["תחילה", "לגרים"]) ∧
    (hits.length = 3 ∧ 44 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 40).take 6 = ["אלהי", "אברהם", "ולא", "אלהי", "יצחק", "ויעקב"] ∧
     (words.drop 46).take 3 = ["אלא", "אלהי", "אברהם"]) ∧
    (((words.drop (hits.headD 0)).take 4).map letters = formula ++ formula) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaPsalmThreeInvocations
