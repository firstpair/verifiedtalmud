import VerifiedTalmud.Catalog
/-! 5b:2. The flags record concealment and communication through a dream. Rav Yosef gives a separate consolation, which is not modeled. -/
namespace Talmud.HiddenFaceDream
open Catalog

def words : List String := ["(דברים", "לא,", "יח)", "ואנכי", "הסתר", "אסתיר", "פני", "ביום", "ההוא", "אמר", "רבא", "אמר", "הקב\"ה", "אף", "על", "פי", "שהסתרתי", "פני", "מהם", "בחלום", "אדבר", "בו", "רב", "יוסף", "אמר", "ידו", "נטויה", "עלינו", "שנאמר", "(ישעיהו", "נא,", "טז)", "ובצל", "ידי", "כסיתיך"]

abbrev addressed (hidden dream : Bool) := !hidden || dream

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 9 = ["אף", "על", "פי", "שהסתרתי", "פני", "מהם", "בחלום", "אדבר", "בו"]) ∧
    (addressed true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 3 = ["ידו", "נטויה", "עלינו"]) ∧
    (addressed false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HiddenFaceDream
