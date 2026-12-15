import VerifiedTalmud.Catalog
/-! 44a:23. The first flag marks remarrying one’s own divorcée, the second that the case is one the tannaim dispute. Rav Yosef reports from Rabbi Shimon son of Rabbi (ר"ש ב"ר, as the English reads) that all agree in his case. Rabbi Shimon son of Rabbi and Rav Yosef are two named transmitters; with the Gemara that cites them, three links. -/
namespace Talmud.AllAgreeOnRemarryingADivorcee
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "אמר", "ר\"ש", "ב\"ר", "הכל", "מודים", "במחזיר", "גרושתו"]

abbrev disputed (remarriesDivorcee otherCase : Bool) : Bool := !remarriesDivorcee && otherCase
abbrev links (n : Nat) : Nat := n + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 4).take 2 = ["ר\"ש", "ב\"ר"]) else
  false

theorem textualCase (r o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 6).take 4 = ["הכל", "מודים", "במחזיר", "גרושתו"]) ∧
    (disputed r o = true ↔ r = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence (t : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "יוסף", "אמר"]) ∧
    (t = 2 → links t = 3) := by
  refine ⟨by decide, ?_⟩
  unfold links
  omega

end Talmud.AllAgreeOnRemarryingADivorcee
