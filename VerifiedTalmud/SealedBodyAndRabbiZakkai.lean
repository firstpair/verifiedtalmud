import VerifiedTalmud.Catalog
/-! 23b:16–17. No; the flags mark a sealed body and a formed fetus. Rabbi (Yehuda HaNasi) defines a sealed body as one from which so much is missing that a living person would die. Rabbi Zakkai; his measure is given in the next paragraph, outside this range. -/
namespace Talmud.SealedBodyAndRabbiZakkai
open Catalog

def paragraph16 : List String := ["ת\"ר", "המפלת", "גוף", "אטום", "אין", "אמו", "טמאה", "לידה", "ואיזהו", "גוף", "אטום", "רבי", "אומר", "כדי", "שינטל", "מן", "החי", "וימות"]
def paragraph17 : List String := ["וכמה", "ינטל", "מן", "החי", "וימות", "רבי", "זכאי", "אומר"]

def words : List String := paragraph16 ++ paragraph17
abbrev motherImpure (sealedBody formed : Bool) : Bool := !sealedBody && formed
abbrev answersHowMuch (p : Person) : Bool := decide (p = «rabbi-zakkai»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 11).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-zakkai» then decide ((words.drop 23).take 2 = ["רבי", "זכאי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-zakkai» = true ∧
     (words.drop 1).take 7 = ["המפלת", "גוף", "אטום", "אין", "אמו", "טמאה", "לידה"]) ∧
    (motherImpure true f = false ∧ motherImpure false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-zakkai» = true ∧
     (words.drop 18).take 5 = ["וכמה", "ינטל", "מן", "החי", "וימות"]) ∧
    (∀ p : Person, answersHowMuch p = true → p = «rabbi-zakkai») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.SealedBodyAndRabbiZakkai
