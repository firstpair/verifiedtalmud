import VerifiedTalmud.Catalog
/-! 19a:1–2. The third of Tishrei is already the day Gedaliah son of Ahikam was killed, so Rav says the scroll’s entry is needed to forbid fasting on the day before it, the second. The New Moon is Torah law, and Torah law needs no reinforcement, so a day adjacent to it is not protected for that reason. The first flag marks a Torah-law festival, the second a day adjacent to it. -/
namespace Talmud.RavOnTheDayBeforeGedaliahsFast
open Catalog

def paragraph1 : List String := ["ותיפוק", "ליה", "דהוה", "ליה", "יום", "שנהרג", "בו", "גדליה", "בן", "אחיקם", "אמר", "רב", "לא", "נצרכה", "אלא", "לאסור", "את", "שלפניו"]
def paragraph2 : List String := ["שלפניו", "נמי", "תיפוק", "ליה", "דהוה", "ליה", "יום", "שלאחר", "ר\"ח", "ר\"ח", "דאורייתא", "ודאורייתא", "לא", "בעי", "חיזוק"]

def words : List String := paragraph1 ++ paragraph2
abbrev bannedBefore (marked d : Nat) : Bool := d + 1 == marked
abbrev needsReinforcement (torahLaw adjacent : Bool) : Bool := adjacent && !torahLaw

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 2 = ["אמר", "רב"]) else
  if p = «gedaliah» then decide ((words.drop 7).take 1 = ["גדליה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «gedaliah» = true ∧
     (words.drop 12).take 6 = ["לא", "נצרכה", "אלא", "לאסור", "את", "שלפניו"]) ∧
    (bannedBefore 3 2 = true ∧ bannedBefore 3 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «gedaliah» = true ∧
     (words.drop 27).take 6 = ["ר\"ח", "דאורייתא", "ודאורייתא", "לא", "בעי", "חיזוק"]) ∧
    (needsReinforcement true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavOnTheDayBeforeGedaliahsFast
