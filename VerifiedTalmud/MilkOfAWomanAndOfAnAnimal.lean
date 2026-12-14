import VerifiedTalmud.Catalog
/-! 143b:7–8. The first flag says the milk is a woman’s, the second that it flowed with intent. A woman’s milk renders food susceptible whether or not it was wanted; an animal’s only when wanted. The Gemara asks how Rabbi Yehuda can forbid undesignated liquids. Rabbi Akiva argued that animal milk, serving adults as well, should be susceptible even when unwanted. The Sages answer that a woman’s milk is susceptible without intent because the blood of her wound is impure; the blood of an animal’s wound is pure, so the argument fails. The first flag says the wound blood is impure. -/
namespace Talmud.MilkOfAWomanAndOfAnAnimal
open Catalog

def paragraph7 : List String := ["וסבר", "רבי", "יהודה", "סתם", "אסור", "והתנן", "חלב", "האשה", "מטמא", "לרצון", "ושלא", "לרצון", "חלב", "בהמה", "אינו", "מטמא", "אלא", "לרצון"]
def paragraph8 : List String := ["אמר", "ר'", "עקיבא", "קל", "וחומר", "הוא", "ומה", "חלב", "האשה", "שאינו", "מיוחד", "אלא", "לקטנים", "מטמא", "לרצון", "ושלא", "לרצון", "חלב", "הבהמה", "שמיוחד", "בין", "לקטנים", "בין", "לגדולים", "אינו", "דין", "שיטמא", "בין", "לרצון", "ובין", "שלא", "לרצון", "אמרו", "לו", "אם", "טמא", "חלב", "האשה", "שלא", "לרצון", "שדם", "מגפתה", "טמא", "יטמא", "חלב", "הבהמה"]

def words : List String := paragraph7 ++ paragraph8
abbrev susceptible (womansMilk intended : Bool) : Bool := womansMilk || intended
abbrev sagesReply (woundBloodImpure intended : Bool) : Bool := woundBloodImpure || intended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["וסבר", "רבי", "יהודה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 4 = ["אמר", "ר'", "עקיבא", "קל"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 6 = ["חלב", "האשה", "מטמא", "לרצון", "ושלא", "לרצון"]) ∧
    (susceptible true i = true ∧ susceptible false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 52).take 9 = ["אם", "טמא", "חלב", "האשה", "שלא", "לרצון", "שדם", "מגפתה", "טמא"]) ∧
    (sagesReply true false = true ∧ sagesReply false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MilkOfAWomanAndOfAnAnimal
