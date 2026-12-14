import VerifiedTalmud.Catalog
/-! 42a:10–11. The variable m is the number of defects in any list drawn only from those said to Moses at Sinai. The mnemonic is read as four cases, as the discussion after this explains, and seven rulings are added. -/
namespace Talmud.EighteenShownToMoses
open Catalog

def paragraph10 : List String := ["ואידך", "נמי", "מבעי", "ליה", "לכדתנא", "דבי", "ר'", "ישמעאל", "אין", "ה\"נ", "אלא", "טרפה", "חיה", "מנא", "ליה", "נפקא", "ליה", "מאידך", "תנא", "דבי", "ר'", "ישמעאל", "דתנא", "דבי", "ר'", "ישמעאל", "(ויקרא", "יא,", "מז)", "בין", "החיה", "הנאכלת", "ובין", "החיה", "אשר", "לא", "תאכל", "אלו", "שמונה", "עשרה", "טרפות", "שנאמרו", "למשה", "מסיני"]
def paragraph11 : List String := ["ותו", "ליכא", "והא", "איכא", "בסגר", "ושב", "שמעתתא"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 42).take 2 = ["למשה", "מסיני"]) else
  false

theorem textualCase (n m : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 37).take 7 = ["אלו", "שמונה", "עשרה", "טרפות", "שנאמרו", "למשה", "מסיני"]) ∧
    (n = 18 → m ≤ n → m ≤ 18) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n b s : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 46).take 5 = ["והא", "איכא", "בסגר", "ושב", "שמעתתא"]) ∧
    (n = 18 → b = 4 → s = 7 → n + b + s = 29) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EighteenShownToMoses
