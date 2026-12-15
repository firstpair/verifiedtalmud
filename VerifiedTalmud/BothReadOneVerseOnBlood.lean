import VerifiedTalmud.Catalog
/-! 101b:13. The flags mark that the Rabbis and Rabbi Yehuda each derive their view from the verse. Rabbi Yoḥanan says both derive it from one verse. The flags mark that the substance is blood and that it is the life. The verse forbids blood, for the blood is the life. -/
namespace Talmud.BothReadOneVerseOnBlood
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "ושניהן", "מקרא", "אחד", "דרשו", "(דברים", "יב,", "כג)", "רק", "חזק", "לבלתי", "אכול", "הדם", "כי", "הדם", "הוא", "הנפש"]

abbrev sameVerse (rabbisVerse yehudaVerse : Bool) : Bool := rabbisVerse == yehudaVerse
abbrev bloodForbidden (isBlood isLife : Bool) : Bool := isBlood && isLife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["ושניהן", "מקרא", "אחד", "דרשו"]) ∧
    (sameVerse true y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (b l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["רק", "חזק", "לבלתי", "אכול", "הדם"]) ∧
    (bloodForbidden b l = true → b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.BothReadOneVerseOnBlood
