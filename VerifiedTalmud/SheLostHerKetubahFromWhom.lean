import VerifiedTalmud.Catalog
/-! 95a:15–16. Rav Nahman bar Yitzhak: only against the second buyer, for whom she signed. The first flag reads “lost” as entirely lost, the second marks a buyer she signed for. Rava gives two replies: “lost” means entirely, and a baraita on a creditor who waived his claim against the second buyer loses against the first as well. -/
namespace Talmud.SheLostHerKetubahFromWhom
open Catalog

def paragraph15 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מאי", "איבדה", "איבדה", "משני"]
def paragraph16 : List String := ["אמר", "רבא", "שתי", "תשובות", "בדבר", "חדא", "דאיבדה", "לגמרי", "משמע", "ועוד", "תניא", "לוה", "מן", "האחד", "ומכר", "נכסיו", "לשנים", "וכתב", "בעל", "חוב", "ללוקח", "שני", "דין", "ודברים", "אין", "לי", "עמך", "אין", "לו", "על", "לוקח", "ראשון", "כלום", "מפני", "שיכול", "לומר", "הנחתי", "לך", "מקום", "לגבות", "הימנו"]

def words : List String := paragraph15 ++ paragraph16
abbrev collectsFromFirst (lostEntirely firstSigned : Bool) := !lostEntirely && !firstSigned

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["מאי", "איבדה", "איבדה", "משני"]) ∧
    (collectsFromFirst false false = true ∧ collectsFromFirst l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["חדא", "דאיבדה", "לגמרי", "משמע"]) ∧
    (collectsFromFirst true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SheLostHerKetubahFromWhom
