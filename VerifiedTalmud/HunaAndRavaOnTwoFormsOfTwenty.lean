import VerifiedTalmud.Catalog
/-! 29b:17–18. After the age is written out, its abbreviated form occurs twice, once following the word for until and once after reaching. The correction keeps both opening words for duration while expanding the final word into two. The modification concerns the predicate. -/
namespace Talmud.HunaAndRavaOnTwoFormsOfTwenty
open Catalog

def paragraph17 : List String := ["רב", "הונא", "לטעמיה", "דאמר", "בן", "עשרים", "שנה", "ולא", "נשא", "אשה", "כל", "ימיו", "בעבירה", "בעבירה", "סלקא", "דעתך", "אלא", "אימא", "כל", "ימיו", "בהרהור", "עבירה"]
def paragraph18 : List String := ["אמר", "רבא", "וכן", "תנא", "דבי", "ר'", "ישמעאל", "עד", "כ'", "שנה", "יושב", "הקב\"ה", "ומצפה", "לאדם", "מתי", "ישא", "אשה", "כיון", "שהגיע", "כ'", "ולא", "נשא", "אומר", "תיפח", "עצמותיו"]

def words : List String := paragraph17 ++ paragraph18
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 30).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 3 = ["בן", "עשרים", "שנה"] ∧
     (words.drop 29).take 3 = ["עד", "כ'", "שנה"] ∧
     (words.drop 39).take 3 = ["כיון", "שהגיע", "כ'"]) ∧
    (hits = [29 + 1, 39 + 2] ∧ 5 < hits.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 3 = ["כל", "ימיו", "בעבירה"] ∧
     (words.drop 16).take 6 = ["אלא", "אימא", "כל", "ימיו", "בהרהור", "עבירה"]) ∧
    (let a := (words.drop 10).take 3; let b := (words.drop 18).take 4; a.take 2 = b.take 2 ∧ a[2]? ≠ b[2]? ∧ a.length + 1 = b.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaAndRavaOnTwoFormsOfTwenty
