import VerifiedTalmud.Catalog
/-! 79b:2. The first flag takes Rabbi Eliezer’s view; the second says the animal is a koy. A mixture of goat and ewe is not a koy, and all agree the prohibition applies. The koy born of a he-goat and a doe: Rabbi Eliezer exempts it and the Sages apply the prohibition. Rabbi Eliezer is taken as Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.KoyAndItselfAndItsOffspring
open Catalog

def words : List String := ["תנו", "רבנן", "אותו", "ואת", "בנו", "נוהג", "בכלאים", "ובכוי", "רבי", "אליעזר", "אומר", "כלאים", "הבא", "מן", "העז", "ומן", "הרחל", "אותו", "ואת", "בנו", "נוהג", "בו", "כוי", "אין", "אותו", "ואת", "בנו", "נוהג", "בו", "אמר", "רב", "חסדא", "איזהו", "כוי", "שנחלקו", "בו", "רבי", "אליעזר", "וחכמים", "זה", "הבא", "מן", "התייש", "ומן", "הצבייה"]

abbrev itselfAndOffspringApplies (eliezerView isKoy : Bool) := !eliezerView || !isKoy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 4 = ["רבי", "אליעזר", "אומר", "כלאים"]) else
  if p = «rav-chisda» then decide ((words.drop 29).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 11 = ["כלאים", "הבא", "מן", "העז", "ומן", "הרחל", "אותו", "ואת", "בנו", "נוהג", "בו"]) ∧
    (itselfAndOffspringApplies e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 39).take 6 = ["זה", "הבא", "מן", "התייש", "ומן", "הצבייה"]) ∧
    (itselfAndOffspringApplies e true = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.KoyAndItselfAndItsOffspring
