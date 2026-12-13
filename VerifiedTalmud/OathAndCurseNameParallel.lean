import VerifiedTalmud.Catalog
/-! 35b:24. In the position Abaye assigns to Rabbi Ḥanina bar Idi, the requirement of the Name in each positive case transfers to the corresponding prohibition. Assuming both positive premises fixes both conclusions. Pairwise transfer alone allows the oath and curse requirements to differ if their positive premises differ. Their agreement uses the content of both premises. -/
namespace Talmud.OathAndCurseNameParallel
open Catalog

def words : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "רבי", "חנינא", "בר", "אידי", "הא", "רבנן", "דתניא", "רבי", "חנינא", "בר", "אידי", "אומר", "הואיל", "ואמרה", "תורה", "השבע", "ואל", "תשבע", "קלל", "ואל", "תקלל", "מה", "השבע", "בשם", "אף", "לא", "תשבע", "בשם", "מה", "קלל", "בשם", "אף", "לא", "תקלל", "בשם"]

def aligned (positive negative : Bool) := positive = negative

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (oath curse : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 26).take 7 = ["מה", "השבע", "בשם", "אף", "לא", "תשבע", "בשם"] ∧
     (words.drop 33).take 7 = ["מה", "קלל", "בשם", "אף", "לא", "תקלל", "בשם"]) ∧
    (aligned true oath ∧ aligned true curse ↔ oath = true ∧ curse = true) := by
  refine ⟨by decide, ?_⟩
  simp [aligned, eq_comm]

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 9 = ["הואיל", "ואמרה", "תורה", "השבע", "ואל", "תשבע", "קלל", "ואל", "תקלל"]) ∧
    (aligned true true ∧ aligned false false ∧ (true : Bool) ≠ false) := by
  refine ⟨by decide, ?_⟩
  simp [aligned]

end Talmud.OathAndCurseNameParallel
