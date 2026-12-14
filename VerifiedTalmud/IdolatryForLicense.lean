import VerifiedTalmud.Catalog
/-! 63b:19–20. The flags mark knowing that idolatry has no substance and wanting license for forbidden relations in public. The first flag marks real longing, as Rabbi Elazar reads “as they remember their sons,” the second the claim that worship was only for license; together they conflict, as the Gemara then resolves. -/
namespace Talmud.IdolatryForLicense
open Catalog

def paragraph19 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "יודעין", "היו", "ישראל", "בעבודת", "כוכבים", "שאין", "בה", "ממש", "ולא", "עבדו", "עבודת", "כוכבים", "אלא", "להתיר", "להם", "עריות", "בפרהסיא"]
def paragraph20 : List String := ["מתיב", "רב", "משרשיא", "(ירמיהו", "יז,", "ב)", "כזכור", "בניהם", "מזבחותם", "וגו'", "וא\"ר", "אלעזר", "כאדם", "שיש", "לו", "געגועין", "על", "בנו"]

def words : List String := paragraph19 ++ paragraph20
abbrev motive (knewNoSubstance wantedLicense : Bool) := knewNoSubstance && wantedLicense
abbrev contradicts (realLonging onlyForLicense : Bool) := realLonging && onlyForLicense

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "יודעין"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 23).take 2 = ["רב", "משרשיא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 33).take 2 = ["אלעזר", "כאדם"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 9 = ["ולא", "עבדו", "עבודת", "כוכבים", "אלא", "להתיר", "להם", "עריות", "בפרהסיא"]) ∧
    (motive true true = true ∧ motive k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 34).take 6 = ["כאדם", "שיש", "לו", "געגועין", "על", "בנו"]) ∧
    (contradicts true true = true ∧ contradicts false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.IdolatryForLicense
