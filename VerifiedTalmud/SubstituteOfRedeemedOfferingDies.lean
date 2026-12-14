import VerifiedTalmud.Catalog
/-! 16a:6–8. The first flag marks a substitute made after the redemption, the second the substitute of a firstborn or tithe. That substitute must be left to die. Each substitute bears its mother’s name: a firstborn or tithe is eaten with its blemish by the owner, so its substitute is too. -/
namespace Talmud.SubstituteOfRedeemedOfferingDies
open Catalog

def paragraph6 : List String := ["בין", "לפני", "פדיונו", "בין", "לאחר", "פדיונו", "עושה", "תמורה:", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "ותמורתו", "לאחר", "פדיונו", "מתה", "מאי", "טעמא", "היכי", "ליעביד", "ליקרביה", "מכח", "קדושה", "דחויה", "קאתיא", "ליפרקה", "לא", "אלימא", "למיתפס", "פדיונה", "הלכך", "מתה"]
def paragraph7 : List String := ["מתקיף", "לה", "רב", "עמרם", "ותיתכיל", "במומה", "לבעלים", "וכי", "מה", "בין", "זו", "לתמורת", "בכור", "ומעשר", "דתנן", "תמורת", "בכור", "ומעשר", "הן", "וולדן", "וולד", "ולדן", "עד", "סוף", "כל", "העולם", "הרי", "הן", "כבכור", "ומעשר", "ויאכלו", "במומן", "לבעלים"]
def paragraph8 : List String := ["אמר", "ליה", "אביי", "זה", "שם", "אמו", "עליו", "וזה", "שם", "אמו", "עליו", "זה", "כולו", "תמורת", "בכור", "ומעשר", "מיקריא", "מה", "בכור", "ומעשר", "במומן", "מיתאכלן", "לבעלים", "אף", "תמורתן", "מיתאכלא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev eatenBlemished (firstbornOrTithe : Bool) : Bool := firstbornOrTithe
abbrev substituteDies (redeemedBefore firstbornOrTithe : Bool) : Bool := redeemedBefore && !firstbornOrTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 10).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  if p = «rav-amram» then decide ((words.drop 34).take 4 = ["מתקיף", "לה", "רב", "עמרם"]) else
  if p = «abaye» then decide ((words.drop 67).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 4 = ["ותמורתו", "לאחר", "פדיונו", "מתה"]) ∧
    (substituteDies true false = true ∧ substituteDies true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 70).take 8 = ["זה", "שם", "אמו", "עליו", "וזה", "שם", "אמו", "עליו"]) ∧
    (eatenBlemished true = true ∧ substituteDies r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SubstituteOfRedeemedOfferingDies
