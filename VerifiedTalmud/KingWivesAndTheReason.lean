import VerifiedTalmud.Catalog
/-! 115a:12–13. The first flag takes Rabbi Yehuda’s view, the second says the wife would turn his heart. Rabbi Yehuda lets the king take more provided they do not turn his heart; Rabbi Shimon (ר״ש in a baraita, taken as Rabbi Shimon bar Yoḥai) forbids even one who turns his heart and forbids more in any case. The first flag takes Rabbi Yehuda’s view, the second says the verse states its reason. Here the verse itself says “that his heart not turn away”, so even he applies it. -/
namespace Talmud.KingWivesAndTheReason
open Catalog

def paragraph12 : List String := ["דתניא", "(דברים", "יז,", "יז)", "ולא", "ירבה", "לו", "נשים", "ר'", "יהודה", "אומר", "מרבה", "הוא", "ובלבד", "שלא", "יהו", "מסירות", "את", "לבו", "ר\"ש", "אומר", "אפילו", "אחת", "והיא", "מסירה", "את", "לבו", "ה\"ז", "לא", "ישאנה", "א\"כ", "מה", "ת\"ל", "ולא", "ירבה", "לו", "נשים", "אפילו", "כאביגיל"]
def paragraph13 : List String := ["לעולם", "ר'", "יהודה", "לא", "דריש", "טעמא", "דקרא", "ושאני", "הכא", "דמפרש", "קרא", "ולא", "ירבה", "לו", "נשים", "ולא", "יסור", "מאי", "טעמא", "לא", "ירבה", "לו", "נשים", "משום", "דלא", "יסור"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayTakeMore (yehudaView turnsHeart : Bool) : Bool := yehudaView && !turnsHeart
abbrev expoundsReason (yehudaView reasonWritten : Bool) : Bool := !yehudaView || reasonWritten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 4 = ["ר'", "יהודה", "אומר", "מרבה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 3 = ["ר\"ש", "אומר", "אפילו"]) else
  false

theorem textualCase (y t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 8 = ["מרבה", "הוא", "ובלבד", "שלא", "יהו", "מסירות", "את", "לבו"]) ∧
    (mayTakeMore true false = true ∧ mayTakeMore y true = false ∧ mayTakeMore false t = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 4 = ["ושאני", "הכא", "דמפרש", "קרא"]) ∧
    (expoundsReason true true = true ∧ expoundsReason true false = false ∧ expoundsReason false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.KingWivesAndTheReason
