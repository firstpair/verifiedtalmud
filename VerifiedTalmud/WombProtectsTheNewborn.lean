import VerifiedTalmud.Catalog
/-! 51a:13. The flags mark that the animal fell and that it was in the womb. Inside the womb there is no concern; only a fall outside raises it. The speaker, written ר״נ, is left unnamed because the abbreviation is not settled here. The flags mark that the baraita concerns a one-day-old infant and that it treats the womb as protecting him. Rava says the baraita supports the ruling with both. -/
namespace Talmud.WombProtectsTheNewborn
open Catalog

def words : List String := ["אמר", "ר\"נ", "בית", "הרחם", "אין", "בו", "משום", "ריסוקי", "אברים", "א\"ל", "רבא", "לר\"נ", "תניא", "דמסייע", "לך", "תינוק", "בן", "יום", "אחד"]

abbrev shatterConcern (fell inWomb : Bool) : Bool := fell && !inWomb
abbrev baraitaSupports (dayOld wombProtects : Bool) : Bool := dayOld && wombProtects

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase (f w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["בית", "הרחם", "אין", "בו", "משום", "ריסוקי", "אברים"]) ∧
    (shatterConcern f w = true ↔ f = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (d w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["תינוק", "בן", "יום", "אחד"]) ∧
    (baraitaSupports d w = true ↔ d = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.WombProtectsTheNewborn
