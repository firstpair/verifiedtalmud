import VerifiedTalmud.Catalog
/-! 83b:6. The proposed answer distinguishes the rabbinic tithe of vegetables from the Torah prohibition concerning untithed grain. Allowing the earlier case while disallowing the second is a counterexample to an unrestricted transfer. If one both extended permission from vegetables to grain and allowed the earlier case, one would be committed to permission for grain. The passage raises concern about extending the potted-plant exception. -/
namespace Talmud.VegetablesAndGrainDistinction
open Catalog

def words : List String := ["אפי'", "תימא", "רבי", "עד", "כאן", "לא", "קאמר", "רבי", "התם", "אלא", "לענין", "מעשר", "ירק", "דרבנן", "אבל", "במעשר", "דגן", "דטבל", "דאורייתא", "הוא", "אפי'", "רבי", "מודה", "דאי", "שרית", "ליה", "בעציץ", "שאינו", "נקוב", "אתי", "למיכל", "בעציץ", "שהוא", "נקוב"]

def extensionTest (vegetable grain : Bool) := !vegetable || grain

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["תימא", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 11 = ["עד", "כאן", "לא", "קאמר", "רבי", "התם", "אלא", "לענין", "מעשר", "ירק", "דרבנן"] ∧
     (words.drop 14).take 6 = ["אבל", "במעשר", "דגן", "דטבל", "דאורייתא", "הוא"]) ∧
    (extensionTest true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 23).take 11 = ["דאי", "שרית", "ליה", "בעציץ", "שאינו", "נקוב", "אתי", "למיכל", "בעציץ", "שהוא", "נקוב"]) ∧
    (extensionTest true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.VegetablesAndGrainDistinction
