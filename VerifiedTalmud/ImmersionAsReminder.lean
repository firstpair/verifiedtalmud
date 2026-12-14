import VerifiedTalmud.Catalog
/-! 30b:12. The flags mark ben Zoma’s view that the immersion is required by Torah law and the view, given in Rabbi Yehuda’s name by abbreviation, that it only recalls an old impurity. On the second view it is not a Torah immersion. On ben Zoma’s view, with no reminder theory, the immersion is a Torah duty. -/
namespace Talmud.ImmersionAsReminder
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "יוסף", "(לר\"י", "דאמר", "סרך)", "טבילה", "(היא)", "זו"]

abbrev torahImmersion (benZomaView ancillaryView : Bool) := benZomaView && !ancillaryView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אביי", "לרב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 6 = ["(לר\"י", "דאמר", "סרך)", "טבילה", "(היא)", "זו"]) ∧
    (torahImmersion b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 3 = ["אביי", "לרב", "יוסף"]) ∧
    (torahImmersion true false = true ∧ torahImmersion false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ImmersionAsReminder
