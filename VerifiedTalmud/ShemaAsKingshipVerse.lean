import VerifiedTalmud.Catalog
/-! 32b:15–16. The Torah has three explicit verses of kingship, and ten verses are required for the blessing. The first flag marks a verse that names God as king; the second, following Rabbi Yose, who counts “Hear O Israel” as kingship. Rabbi Yehuda does not. -/
namespace Talmud.ShemaAsKingshipVerse
open Catalog

def paragraph15 : List String := ["בשלמא", "זכרונות", "ושופרות", "איכא", "טובא", "אלא", "מלכיות", "תלת", "הוא", "דהויין", "(במדבר", "כג,", "כא)", "ה'", "אלהיו", "עמו", "ותרועת", "מלך", "בו", "(דברים", "לג,", "ה)", "ויהי", "בישורון", "מלך", "(שמות", "טו,", "יח)", "ה'", "ימלוך", "לעולם", "ועד", "ואנן", "בעינן", "עשר", "וליכא"]
def paragraph16 : List String := ["אמר", "רב", "הונא", "ת\"ש", "(דברים", "ו,", "ד)", "שמע", "ישראל", "ה'", "אלהינו", "ה'", "אחד", "מלכות", "דברי", "ר'", "יוסי", "ר'", "יהודה", "אומר", "אינה", "מלכות"]

def words : List String := paragraph15 ++ paragraph16
abbrev kingshipVerses : Nat := 3
abbrev required : Nat := 10
abbrev countsAsKingship (explicitKing followsYose : Bool) := explicitKing || followsYose

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 36).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 51).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 53).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 4 = ["ואנן", "בעינן", "עשר", "וליכא"]) ∧
    (m = required - kingshipVerses → m = 7) := by
  refine ⟨by decide, ?_⟩
  unfold required kingshipVerses
  omega

theorem consequence (e y : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 3 = ["אחד", "מלכות", "דברי"]) ∧
    (countsAsKingship e y = false ↔ (e = false ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases y <;> decide

end Talmud.ShemaAsKingshipVerse
