import VerifiedTalmud.Catalog
/-! 56a:6. The exposition of Ecclesiastes assigns south to daytime and north to nighttime. This records the text’s interpretation. East and west follow the repeated turning expression. Their description alternates rather than assigning each a single fixed verb. -/
namespace Talmud.SouthByDayAndNorthByNight
open Catalog

def words : List String := ["שנאמר", "(קהלת", "א,", "ו)", "הולך", "אל", "דרום", "וסובב", "אל", "צפון", "הולך", "אל", "דרום", "ביום", "וסובב", "אל", "צפון", "בלילה", "סובב", "סובב", "הולך", "הרוח", "אלו", "פני", "מזרח", "ופני", "מערב", "פעמים", "מהלכתן", "ופעמים", "מסבבתן"]

abbrev directions125 := (words[12]!,words[16]!,words[24]!,words[26]!)

theorem textualCase  :
    ((words.drop 10).take 8 = ["הולך", "אל", "דרום", "ביום", "וסובב", "אל", "צפון", "בלילה"]) ∧
    (directions125.1 = "דרום" ∧ words[13]? = some "ביום" ∧ directions125.2.1 = "צפון" ∧ words[17]? = some "בלילה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 9 = ["אלו", "פני", "מזרח", "ופני", "מערב", "פעמים", "מהלכתן", "ופעמים", "מסבבתן"]) ∧
    (directions125.2.2 = ("מזרח","מערב") ∧ words[27]? = some "פעמים" ∧ words[29]? = some "ופעמים") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SouthByDayAndNorthByNight
