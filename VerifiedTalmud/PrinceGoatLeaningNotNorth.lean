import VerifiedTalmud.Catalog
/-! 55b:18–20. The first flag says the offering is a king’s goat sin offering, the second that it is the goat brought by Nahshon at the dedication of the altar. The king’s goat is slaughtered in the north; Nahshon’s goat is not. Rabbi Yehuda includes Nahshon’s goat in the requirement of leaning hands, so one might have extended the north as well. The model shows the goat included for leaning but not for the north. -/
namespace Talmud.PrinceGoatLeaningNotNorth
open Catalog

def paragraph18 : List String := ["אותו", "בצפון", "ואין", "שעיר", "נחשון", "בצפון"]
def paragraph19 : List String := ["סד\"א", "הואיל", "ואיתרבי", "לענין", "סמיכה", "ליתרבי", "נמי", "לענין", "צפון", "קמ\"ל"]
def paragraph20 : List String := ["וסמיכה", "גופה", "מנלן", "דתניא", "(ויקרא", "ד,", "כד)", "וסמך", "ידו", "על", "ראש", "השעיר", "לרבות", "שעיר", "נחשון", "לסמיכה", "דברי", "רבי", "יהודה", "ר\"ש", "אומר"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev needsNorth (kingGoat nahshonGoat : Bool) : Bool := kingGoat && !nahshonGoat
abbrev needsLeaning (kingGoat nahshonGoat : Bool) : Bool := kingGoat || nahshonGoat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אותו", "בצפון", "ואין", "שעיר", "נחשון", "בצפון"]) ∧
    (needsNorth true false = true ∧ needsNorth k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 7 = ["לרבות", "שעיר", "נחשון", "לסמיכה", "דברי", "רבי", "יהודה"]) ∧
    (needsLeaning false true = true ∧ needsNorth false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrinceGoatLeaningNotNorth
