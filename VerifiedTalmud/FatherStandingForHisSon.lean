import VerifiedTalmud.Catalog
/-! 33b:7–8. The first flag records that the one who might stand is the father, the second the honor of the Nasi’s house, into which the son married. On the Gemara’s conclusion a father need not stand even for a son who is his teacher. Only for the honor of the Nasi’s household; a pupil who is not the father stands for his teacher in any case. -/
namespace Talmud.FatherStandingForHisSon
open Catalog

def paragraph7 : List String := ["איבעיא", "להו", "בנו", "והוא", "רבו", "מהו", "שיעמוד", "אביו", "מפניו", "ת\"ש", "דאמר", "ר'", "יהושע", "בן", "לוי", "אני", "איני", "כדי", "לעמוד", "מפני", "בני", "אלא", "משום", "כבוד", "בית", "נשיא"]
def paragraph8 : List String := ["טעמא", "דאנא", "רביה", "הא", "איהו", "רבאי", "קאימנא", "מקמיה", "ה\"ק", "אני", "איני", "כדי", "לעמוד", "מפני", "בני", "ואפילו", "הוא", "רבאי", "דהא", "אנא", "אבוה", "אלא", "משום", "כבוד", "בית", "נשיא"]

def words : List String := paragraph7 ++ paragraph8
abbrev mustStand (isFather nasiHonor : Bool) := !isFather || nasiHonor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 12).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 15).take 6 = ["אני", "איני", "כדי", "לעמוד", "מפני", "בני"]) ∧
    (mustStand true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 21).take 5 = ["אלא", "משום", "כבוד", "בית", "נשיא"]) ∧
    (mustStand true true = true ∧ mustStand false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherStandingForHisSon
