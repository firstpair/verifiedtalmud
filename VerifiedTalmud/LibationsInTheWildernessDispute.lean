import VerifiedTalmud.Catalog
/-! 37b:1–3. The first flag marks the time after the conquest and settlement of the land, the second Rabbi Akiva’s view. Rabbi Yishmael reads “coming” and “dwelling” as after inheritance and settlement. Rabbi Akiva holds that libations were already offered in the wilderness, before settlement. -/
namespace Talmud.LibationsInTheWildernessDispute
open Catalog

def paragraph1 : List String := ["ביאה", "ומושב", "כתיב", "בהו", "ה\"ק", "ללמד", "שכל", "מקום", "שנאמר", "ביאה", "ומושב", "אינו", "אלא", "לאחר", "ירושה", "וישיבה", "דברי", "ר'", "ישמעאל"]
def paragraph2 : List String := ["אי", "הכי", "אמר", "לו", "ר\"ע", "הרי", "שבת", "שנאמר", "בו", "מושבות", "וא\"ל", "שבת", "ק\"ו", "היא", "נימא", "ליה", "אנא", "ביאה", "ומושב", "קאמינא", "חדא", "ועוד", "קאמר", "ליה", "חדא", "דאנא", "ביאה", "ומושב", "קאמינא", "ועוד", "דקא", "אמרת", "הרי", "שבת", "שנאמר", "בו", "מושבות", "שבת", "ק\"ו", "היא"]
def paragraph3 : List String := ["במאי", "קמיפלגי", "בקירבו", "נסכים", "במדבר", "קא", "מיפלגי", "ר'", "ישמעאל", "סבר", "לא", "קירבו", "נסכים", "במדבר", "ור\"ע", "סבר", "קירבו", "נסכים", "במדבר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev libationsApply (afterSettlement followsAkiva : Bool) : Bool := afterSettlement || followsAkiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 3 = ["דברי", "ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 73).take 2 = ["ור\"ע", "סבר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 6 = ["אינו", "אלא", "לאחר", "ירושה", "וישיבה", "דברי"]) ∧
    (libationsApply s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 73).take 5 = ["ור\"ע", "סבר", "קירבו", "נסכים", "במדבר"]) ∧
    (libationsApply false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LibationsInTheWildernessDispute
