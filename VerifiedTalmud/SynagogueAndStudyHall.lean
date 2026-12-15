import VerifiedTalmud.Catalog
/-! 26b:17. In Rav Pappi’s version the study hall has the higher sanctity (rank 2 against the synagogue’s 1), and one may raise a building in sanctity but not lower it. The Hebrew writes Rav Pappi’s source as דר׳; the English reads Rava. Rav Aḥa, whose comment follows, is named in the paragraph. From rank 2 to rank 1 would lower its sanctity, so it is forbidden; Rav Pappa in Rava’s name reverses the ranks and so the rulings. -/
namespace Talmud.SynagogueAndStudyHall
open Catalog

def words : List String := ["(ואמר)", "רב", "פפי", "משמיה", "דר'", "מבי", "כנישתא", "לבי", "רבנן", "שרי", "מבי", "רבנן", "לבי", "כנישתא", "אסיר", "ורב", "פפא", "משמיה", "דרבא", "מתני", "איפכא", "אמר", "רב", "אחא"]

abbrev rankPappi (studyHall : Bool) : Nat := if studyHall then 2 else 1
abbrev conversionAllowed (fromRank toRank : Nat) := decide (fromRank ≤ toRank)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 1).take 2 = ["רב", "פפי"]) else
  if p = «rav-pappa» then decide ((words.drop 15).take 2 = ["ורב", "פפא"]) else
  if p = «rava» then decide ((words.drop 17).take 2 = ["משמיה", "דרבא"]) else
  if p = «rav-aha» then decide ((words.drop 21).take 3 = ["אמר", "רב", "אחא"]) else
  false

theorem textualCase (f t : Nat) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 5).take 5 = ["מבי", "כנישתא", "לבי", "רבנן", "שרי"]) ∧
    (f = rankPappi false → t = rankPappi true → conversionAllowed f t = true) := by
  refine ⟨by decide, ?_⟩
  intro hf ht; subst hf; subst ht; decide

theorem consequence (f t : Nat) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-aha» = true ∧
     (words.drop 10).take 5 = ["מבי", "רבנן", "לבי", "כנישתא", "אסיר"]) ∧
    (f = rankPappi true → t = rankPappi false → conversionAllowed f t = false) := by
  refine ⟨by decide, ?_⟩
  intro hf ht; subst hf; subst ht; decide

end Talmud.SynagogueAndStudyHall
