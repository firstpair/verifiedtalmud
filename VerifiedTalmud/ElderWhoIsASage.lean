import VerifiedTalmud.Catalog
/-! 16a:9–10. The first flag marks an elder, the second that he is a Sage; Abaye reads “elder” as an elder who is also a Sage, so age alone does not qualify. The first flag marks sackcloth and fasting, the second repentance and good deeds; only the deeds bring atonement, as God saw the deeds of Nineveh. -/
namespace Talmud.ElderWhoIsASage
open Catalog

def paragraph9 : List String := ["הזקן", "שבהן", "אומר", "לפניהן", "דברי", "כבושין:", "ת\"ר", "אם", "יש", "זקן", "אומר", "זקן", "ואם", "לאו", "אומר", "חכם", "ואם", "לאו", "אומר", "אדם", "של", "צורה", "אטו", "זקן", "דקאמרי", "אף", "על", "גב", "דלאו", "חכם", "הוא", "אמר", "אביי", "הכי", "קאמר", "אם", "יש", "זקן", "והוא", "חכם", "אומר", "זקן", "והוא", "חכם", "ואם", "לאו", "אומר", "חכם", "ואם", "לאו", "אומר", "אדם", "של", "צורה"]
def paragraph10 : List String := ["אחינו", "לא", "שק", "ותענית", "גורמים", "אלא", "תשובה", "ומעשים", "טובים", "גורמים", "שכן", "מצינו", "באנשי", "נינוה", "שלא", "נאמר", "בהם", "וירא", "האלהים", "את", "שקם", "ואת", "תעניתם", "אלא", "(יונה", "ג,", "י)", "וירא", "האלהים", "את", "מעשיהם", "כי", "שבו", "מדרכם", "הרעה"]

def words : List String := paragraph9 ++ paragraph10
abbrev speaksReproof (elder sage : Bool) := elder && sage
abbrev atonementBy (sackcloth deeds : Bool) := deeds || (sackcloth && deeds)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 31).take 3 = ["אמר", "אביי", "הכי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 35).take 9 = ["אם", "יש", "זקן", "והוא", "חכם", "אומר", "זקן", "והוא", "חכם"]) ∧
    (speaksReproof true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 55).take 9 = ["לא", "שק", "ותענית", "גורמים", "אלא", "תשובה", "ומעשים", "טובים", "גורמים"]) ∧
    (atonementBy s d = d) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.ElderWhoIsASage
