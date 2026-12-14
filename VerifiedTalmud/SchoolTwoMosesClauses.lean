import VerifiedTalmud.Catalog
/-! 8a:21. Read the word immediately preceding each occurrence in the teaching of Rabbi’s school. Both quotation occurrences precede the question. The final use falls between the question and Rabbi Ishmael’s teaching. -/
namespace Talmud.SchoolTwoMosesClauses
open Catalog

def words : List String := ["דבי", "רבי", "תנא", "אמר", "קרא", "(במדבר", "טו,", "כב)", "אשר", "דבר", "ה'", "אל", "משה", "וכתיב", "(במדבר", "טו,", "כג)", "אשר", "צוה", "ה'", "אליכם", "ביד", "משה", "איזו", "היא", "מצוה", "שהיא", "בדיבורו", "של", "הקב\"ה", "וצוה", "על", "ידי", "משה", "הוי", "אומר", "זו", "עבודת", "כוכבים", "דתנא", "רבי", "ישמעאל", "(שמות", "כ,", "ב)", "אנכי", "(שמות", "כ,", "ב)", "ולא", "יהיה", "לך", "מפי", "הגבורה", "שמענום"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 12).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  if p = «moses» then decide ((words.drop 12).take 1 = ["משה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 41).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 5 = ["אשר", "דבר", "ה'", "אל", "משה"] ∧
     (words.drop 17).take 6 = ["אשר", "צוה", "ה'", "אליכם", "ביד", "משה"]) ∧
    (hits.map (fun n => letters (words.getD (n-1) "")) = ["אל","ביד","ידי"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 3 = ["על", "ידי", "משה"] ∧
     (words.drop 39).take 3 = ["דתנא", "רבי", "ישמעאל"]) ∧
    ((hits.filter (· < 23)).length = 2 ∧ 23 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 41) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SchoolTwoMosesClauses
