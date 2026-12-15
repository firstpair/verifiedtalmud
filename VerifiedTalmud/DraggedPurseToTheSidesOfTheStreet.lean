import VerifiedTalmud.Catalog
/-! 31b:6–7. The flag marks Rabbi Eliezer’s view. For him carrying to the sides is carrying into the public domain, so it incurs Shabbat liability. The flag marks a place where the multitudes usually are. They are not usually at the sides, so one acquires there, and for Rabbi Eliezer the act is both theft and a Shabbat violation. -/
namespace Talmud.DraggedPurseToTheSidesOfTheStreet
open Catalog

def paragraph6 : List String := ["וכמאן", "אי", "כר'", "אליעזר", "דאמר", "צידי", "רה\"ר", "כרה\"ר", "דמו", "איסור", "שבת", "איכא", "איסור", "גניבה", "ליכא", "אי", "כרבנן", "דאמרי", "צידי", "רה\"ר", "לאו", "כרה\"ר", "דמו", "איסור", "גניבה", "איכא", "איסור", "שבת", "ליכא"]
def paragraph7 : List String := ["לעולם", "כר'", "אליעזר", "וכי", "אמר", "ר\"א", "צידי", "רה\"ר", "כרה\"ר", "דמו", "הני", "מילי", "לענין", "חיובא", "דשבת", "דזימנין", "דדחקי", "רבים", "ועיילי", "להתם", "אבל", "לענין", "מיקנא", "קני", "מ\"ט", "דהא", "לא", "שכיחי", "רבים"]

def words : List String := paragraph6 ++ paragraph7
abbrev shabbatLiable (eliezer : Bool) : Bool := eliezer
abbrev acquiresThere (multitudesUsual : Bool) : Bool := !multitudesUsual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["כר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 4 = ["צידי", "רה\"ר", "כרה\"ר", "דמו"]) ∧
    (shabbatLiable true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 49).take 4 = ["אבל", "לענין", "מיקנא", "קני"]) ∧
    (acquiresThere false = true ∧ shabbatLiable true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DraggedPurseToTheSidesOfTheStreet
