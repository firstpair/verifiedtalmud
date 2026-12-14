import VerifiedTalmud.Catalog
/-! 8a:10–12. Rabbi Elazar lists four; the minor girl’s refusal, where he also rules for Rabbi Eliezer, would be a fifth. The first flag marks that Rabbi Eliezer taught balsam is a fruit, as the son said; the second that the halakha follows him here, which the father’s list of four excludes. Rabbi Pedat is not linked: the catalog’s Rabbi Pedat is a tanna, while this one is the son of Rabbi Elazar. -/
namespace Talmud.BalsamFromFatherAndSon
open Catalog

def paragraph10 : List String := ["וכן", "א\"ר", "אלעזר", "הלכה", "כר\"א", "בד'", "ותו", "ליכא", "והתנן", "רבי", "אליעזר", "אומר", "מלמדין", "את", "הקטנה", "שתמאן", "בו", "וא\"ר", "אלעזר", "הלכה", "כר\"א", "וכי", "תימא", "כי", "א\"ר", "אלעזר", "הלכה", "כר\"א", "בד'", "בסדר", "טהרות", "אבל", "בשאר", "סדרי", "איכא", "ומי", "איכא"]
def paragraph11 : List String := ["והתנן", "הורד", "והכופר", "והלטום", "והקטף", "יש", "להן", "שביעית", "ולדמיהן", "שביעית", "יש", "להן", "ביעור", "ולדמיהן", "ביעור", "וא\"ר", "פדת", "מאן", "תנא", "קטפא", "פירא", "ר\"א"]
def paragraph12 : List String := ["וא\"ר", "זירא", "חזי", "דמינך", "ומאבוך", "קשריתו", "קטפא", "לעלמא", "את", "אמרת", "מאן", "תנא", "קטפא", "פירא", "ר\"א", "ואבוך", "אמר", "הלכה", "כר\"א", "בד'"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev counted (listed exceptions : Nat) : Nat := listed + exceptions
abbrev balsamBound (eliezerTaught halakhaFollows : Bool) := eliezerTaught && halakhaFollows

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["וכן", "א\"ר", "אלעזר", "הלכה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 4 = ["רבי", "אליעזר", "אומר", "מלמדין"]) else
  if p = «rav-zera» then decide ((words.drop 59).take 3 = ["וא\"ר", "זירא", "חזי"]) else
  false

theorem textualCase (l e : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 3).take 5 = ["הלכה", "כר\"א", "בד'", "ותו", "ליכא"]) ∧
    (l = 4 → e = 1 → counted l e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 61).take 6 = ["חזי", "דמינך", "ומאבוך", "קשריתו", "קטפא", "לעלמא"]) ∧
    (balsamBound true f = f ∧ balsamBound false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BalsamFromFatherAndSon
