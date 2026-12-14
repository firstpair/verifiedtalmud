import VerifiedTalmud.Catalog
/-! 65a:5–6. By the birds it dwells with: with impure ones it is impure. The first flag marks that view, the second an impure companion. Rabbi Eliezer of the baraita is taken as Rabbi Eliezer ben Hyrcanus. The Rabbis do not decide by company alone, requiring dwelling and resemblance; on their view company alone makes nothing impure. -/
namespace Talmud.StarlingThatWentWithTheRaven
open Catalog

def paragraph5 : List String := ["אחרים", "אומרים", "שכן", "עם", "טמאים", "טמא", "עם", "טהורים", "טהור"]
def paragraph6 : List String := ["כמאן", "כר'", "אליעזר", "דתניא", "ר\"א", "אומר", "לא", "לחנם", "הלך", "זרזיר", "אצל", "עורב", "אלא", "מפני", "שהוא", "מינו", "אפי'", "תימא", "רבנן", "שכן", "ונדמה", "קאמרינן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev impureByCompany (eliezerView companionImpure : Bool) := eliezerView && companionImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["אליעזר", "דתניא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 4 = ["שכן", "עם", "טמאים", "טמא"]) ∧
    (impureByCompany true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 4 = ["תימא", "רבנן", "שכן", "ונדמה"]) ∧
    (impureByCompany false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StarlingThatWentWithTheRaven
