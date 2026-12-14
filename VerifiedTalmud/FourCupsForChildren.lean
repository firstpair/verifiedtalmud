import VerifiedTalmud.Catalog
/-! 108b:7–8. The flags say the wine has its taste, has its appearance, and Rabbi Yehuda’s rule applies. Rava gives the verse “Do not look at wine when it is red” as his reason. All, men, women and children, are obliged in the four cups. Rabbi Yehuda asks what benefit children have from wine, and has them given other things instead. -/
namespace Talmud.FourCupsForChildren
open Catalog

def paragraph7 : List String := ["רבי", "יהודה", "אומר", "צריך", "שיהא", "בו", "טעם", "ומראה", "אמר", "רבא", "מאי", "טעמא", "דרבי", "יהודה", "דכתיב", "(משלי", "כג,", "לא)", "אל", "תרא", "יין", "כי", "יתאדם"]
def paragraph8 : List String := ["ת\"ר", "הכל", "חייבין", "בארבעה", "כוסות", "הללו", "אחד", "אנשים", "ואחד", "נשים", "ואחד", "תינוקות", "א\"ר", "יהודה", "וכי", "מה", "תועלת", "יש", "לתינוקות", "ביין", "אלא", "מחלקין", "להן"]

def words : List String := paragraph7 ++ paragraph8
abbrev validCup (taste appearance yehudaRule : Bool) : Bool := taste && (appearance || !yehudaRule)
abbrev cupsOfWine (isChild yehudaRule : Bool) : Nat := if isChild && yehudaRule then 0 else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["רבי", "יהודה", "אומר", "צריך"]) else
  if p = «rava» then decide ((words.drop 8).take 3 = ["אמר", "רבא", "מאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["צריך", "שיהא", "בו", "טעם", "ומראה"]) ∧
    (validCup true false true = false ∧ validCup true true true = true ∧ validCup true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 5 = ["הכל", "חייבין", "בארבעה", "כוסות", "הללו"]) ∧
    (cupsOfWine false true = 4 ∧ cupsOfWine true false = 4 ∧ cupsOfWine true true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCupsForChildren
