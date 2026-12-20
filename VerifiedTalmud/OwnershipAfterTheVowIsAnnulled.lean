import VerifiedTalmud.Catalog
/-! 24a:11. In the discussion of Rabbi Yehuda, distinguish meeting an obligation from transferring an animal. Unconditional transfer makes it hers, excluding the branch where his animal returns to the herd. Assume the animal is supplied for the offering and distinguish the case where she already owns it. The alternative reading makes acquisition conditional on continued need. -/
namespace Talmud.OwnershipAfterTheVowIsAnnulled
open Catalog

def words : List String := ["אלא", "היכי", "דמי", "דמשעבד", "לה", "כגון", "דאקנייה", "לה", "וכיון", "דאקני", "לה", "הוה", "דנפשה"]
def context24ap10 : List String := ["איכא", "דאמרי", "מאן", "תנא", "אמר", "רב", "חסדא", "רבי", "יהודה", "היא", "וכי", "משעבד", "לה", "במילתא", "דצריכא", "לה", "במילתא", "דלא", "צריכא", "לה", "לא", "דאי", "רבנן", "לא", "משעבד", "לה", "כלל"]
def context24bp1 : List String := ["רבא", "אמר", "אפי'", "תימא", "רבנן", "כי", "מקני", "לה", "נמי", "במלתא", "דצריכא", "לה", "במילתא", "דלא", "צריכא", "לה", "לא", "מקני", "לה:"]
def context24ap2 : List String := ["מתני'", "האשה", "שנדרה", "בנזיר", "והפרישה", "את", "בהמתה", "ואח\"כ", "היפר", "לה", "בעלה", "אם", "שלו", "היתה", "הבהמה", "תצא", "ותרעה", "בעדר"]


def hers (original outright need : Bool) := original || (outright || need)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context24ap10.drop 4).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context24ap10.drop 7).take 3 = ["רבי", "יהודה", "היא"]) else
  if p = «rava» then decide ((context24bp1.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem objection (need : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context24ap2.drop 11).take 7 = ["אם", "שלו", "היתה", "הבהמה", "תצא", "ותרעה", "בעדר"] ∧
     (words.drop 5).take 8 = ["כגון", "דאקנייה", "לה", "וכיון", "דאקני", "לה", "הוה", "דנפשה"]) ∧
    (hers false true need = true ∧ hers false true need = hers true false need) := by
  refine ⟨by decide, ?_⟩
  cases need <;> decide

theorem condition (h n : Bool) :
    (inPassage «rava» = true ∧
     (context24bp1.drop 12).take 7 = ["במילתא", "דלא", "צריכא", "לה", "לא", "מקני", "לה:"] ∧
     (words.drop 8).take 5 = ["וכיון", "דאקני", "לה", "הוה", "דנפשה"]) ∧
    (hers h false n ≠ hers h true n ↔ h = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

end Talmud.OwnershipAfterTheVowIsAnnulled
