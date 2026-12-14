import VerifiedTalmud.Catalog
/-! 93a:10–13. The first flag marks the victim’s request and the second harm a person can forgive. Rava says no one forgives the loss of a limb; Rav Sheshet and Rabbi Oshaya give the shame to the family. The first flag marks a spoken yes and the second a sarcastic tone. A yes said sarcastically means no, and a no can mean yes. -/
namespace Talmud.YesThatMeansNo
open Catalog

def paragraph10 : List String := ["אמר", "מידי", "שמיע", "לך", "בהא", "אמר", "ליה", "הכי", "אמר", "רב", "ששת", "משום", "פגם", "משפחה"]
def paragraph11 : List String := ["איתמר", "ר'", "אושעיא", "אמר", "משום", "פגם", "משפחה", "רבא", "אמר", "משום", "שאין", "אדם", "מוחל", "על", "ראשי", "אברים", "שלו"]
def paragraph12 : List String := ["רבי", "יוחנן", "אמר", "יש", "הן", "שהוא", "כלאו", "ויש", "לאו", "שהוא", "כהן"]
def paragraph13 : List String := ["תניא", "נמי", "הכי", "הכני", "פצעני", "על", "מנת", "לפטור", "ואמר", "לו", "הן", "הרי", "יש", "הן", "שהוא", "כלאו", "קרע", "את", "כסותי", "על", "מנת", "לפטור", "ואמר", "לו", "לאו", "הרי", "לאו", "שהוא", "כהן:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev exempt (consented forgivable : Bool) := consented && forgivable
abbrev meant (saidYes sarcastic : Bool) := saidYes != sarcastic

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 8).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 16).take 3 = ["אושעיא", "אמר", "משום"]) else
  if p = «rava» then decide ((words.drop 21).take 3 = ["רבא", "אמר", "משום"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 4 = ["רבי", "יוחנן", "אמר", "יש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 7 = ["שאין", "אדם", "מוחל", "על", "ראשי", "אברים", "שלו"]) ∧
    (exempt true false = false ∧ exempt c false = false ∧ exempt true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 8 = ["יש", "הן", "שהוא", "כלאו", "ויש", "לאו", "שהוא", "כהן"]) ∧
    (meant true true = false ∧ meant false true = true ∧ meant y false = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.YesThatMeansNo
