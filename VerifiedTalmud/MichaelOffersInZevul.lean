import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:6–7. The first flag says the place is Zevul, the second that the minister is Michael. Michael, the great minister, offers sacrifice on the heavenly altar there. The first flag says it is night, the second that the singers are the angels of Ma’on. They sing at night and are silent by day out of respect for Israel. -/
namespace Talmud.MichaelOffersInZevul
open Catalog

def paragraph6 : List String := ["זבול", "שבו", "ירושלים", "ובית", "המקדש", "ומזבח", "בנוי", "ומיכאל", "השר", "הגדול", "עומד", "ומקריב", "עליו", "קרבן", "שנאמר", "(מלכים", "א", "ח,", "יג)", "בנה", "בניתי", "בית", "זבול", "לך", "מכון", "לשבתך", "עולמים", "ומנלן", "דאיקרי", "שמים", "דכתיב", "(ישעיהו", "סג,", "טו)", "הבט", "משמים", "וראה", "מזבול", "קדשך", "ותפארתך"]
def paragraph7 : List String := ["מעון", "שבו", "כיתות", "של", "מלאכי", "השרת", "שאומרות", "שירה", "בלילה", "וחשות", "ביום", "מפני", "כבודן", "של", "ישראל", "שנאמר", "(תהלים", "מב,", "ט)", "יומם", "יצוה", "ה'", "חסדו", "ובלילה", "שירה", "עמי"]

def words : List String := paragraph6 ++ paragraph7
abbrev offers (inZevul isMichael : Bool) : Bool := inZevul && isMichael
abbrev sings (night angelsOfMaon : Bool) : Bool := angelsOfMaon && night

def inPassage (p : Person) : Bool :=
  if p = «michael» then decide ((words.drop 7).take 1 = ["ומיכאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «michael» = true ∧
     (words.drop 7).take 7 = ["ומיכאל", "השר", "הגדול", "עומד", "ומקריב", "עליו", "קרבן"]) ∧
    (offers true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Bool) :
    (inPassage «michael» = true ∧
     (words.drop 46).take 5 = ["שאומרות", "שירה", "בלילה", "וחשות", "ביום"]) ∧
    (sings n true = n ∧ sings n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MichaelOffersInZevul
