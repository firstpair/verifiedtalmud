import VerifiedTalmud.Catalog
/-! 56a:6–7. The flags mark the animal, the priest who receives the blood and the slaughterer standing in the north. The verse requires the animal itself to be in the north. Rabbi Aḥiyya reads “it”: the animal must be in the north, and the receiver of the blood must stand there, but the slaughterer may stand elsewhere. -/
namespace Talmud.SlaughtererNeedNotStandNorth
open Catalog

def paragraph6 : List String := ["מדרבי", "אחייה", "נפקא", "דתניא", "רבי", "אחייה", "אומר", "(ויקרא", "א,", "יא)", "ושחט", "אותו", "על", "ירך", "המזבח", "צפונה", "מה", "ת\"ל"]
def paragraph7 : List String := ["לפי", "שמצינו", "במקבל", "שעומד", "בצפון", "ומקבל", "בצפון", "ואם", "עמד", "בדרום", "וקיבל", "בצפון", "פסול", "יכול", "אף", "זה", "כן", "ת\"ל", "אותו", "אותו", "בצפון", "ולא", "השוחט", "צריך", "להיות", "עומד", "בצפון"]

def words : List String := paragraph6 ++ paragraph7
abbrev valid (animalNorth receiverNorth slaughtererNorth : Bool) := animalNorth && receiverNorth

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ahiyya» then decide ((words.drop 4).take 2 = ["רבי", "אחייה"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rebbi-ahiyya» = true ∧
     (words.drop 10).take 6 = ["ושחט", "אותו", "על", "ירך", "המזבח", "צפונה"]) ∧
    (valid false r s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-ahiyya» = true ∧
     (words.drop 37).take 8 = ["אותו", "בצפון", "ולא", "השוחט", "צריך", "להיות", "עומד", "בצפון"]) ∧
    (valid true true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SlaughtererNeedNotStandNorth
