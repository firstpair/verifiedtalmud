import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 94b:8–9. The flags mark Rabbi Akiva’s view and a wife still alive. On his view, relations with the mother-in-law after the wife’s death bring no burning. He reads it as he and one of them, so as Rava explains, burning applies even after the wife’s death; on Rabbi Akiva’s view it does not. -/
namespace Talmud.MotherInLawAfterDeath
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "אי", "ר'", "עקיבא", "ליתני", "נמי", "חמותו", "דהא", "שמעינן", "ליה", "לר\"ע", "דאמר", "חמותו", "לאחר", "מיתה", "לאו", "בשרפה"]
def paragraph9 : List String := ["דתניא", "(ויקרא", "כ,", "יד)", "באש", "ישרפו", "אותו", "ואתהן", "אותו", "ואת", "אחת", "מהן", "דברי", "ר'", "ישמעאל", "ר\"ע", "אומר", "אותו", "ואת", "שתיהן"]

def words : List String := paragraph8 ++ paragraph9
abbrev burned (akivaView wifeAlive : Bool) := !akivaView || wifeAlive

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "אשי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 3 = ["אי", "ר'", "עקיבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 34).take 3 = ["דברי", "ר'", "ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph8.drop 4).take 2 = ["לרב", "כהנא"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 5 = ["חמותו", "לאחר", "מיתה", "לאו", "בשרפה"]) ∧
    (burned true w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 7 = ["אותו", "ואת", "אחת", "מהן", "דברי", "ר'", "ישמעאל"]) ∧
    (burned false w = true ∧ burned true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MotherInLawAfterDeath
