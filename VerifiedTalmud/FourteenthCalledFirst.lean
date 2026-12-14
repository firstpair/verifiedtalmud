import VerifiedTalmud.Catalog
/-! 5a:6. Count days of Nisan. The school’s teaching applies “first” to the fourteenth, the day before the fifteenth. He reads “first” as “preceding.” Let f be the first festival day and d the preceding day. -/
namespace Talmud.FourteenthCalledFirst
open Catalog

def words : List String := ["דבי", "רבי", "ישמעאל", "תנא", "מצינו", "י\"ד", "שנקרא", "ראשון", "שנאמר", "(שמות", "יב,", "יח)", "בראשון", "בארבעה", "עשר", "יום", "לחדש", "רב", "נחמן", "בר", "יצחק", "אמר", "ראשון", "דמעיקרא", "משמע", "דאמר", "קרא", "(איוב", "טו,", "ז)", "הראשון", "אדם", "תולד"]

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 18).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 4 = ["מצינו", "י\"ד", "שנקרא", "ראשון"]) ∧
    (d = 14 → d + 1 = 15) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d f : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 3 = ["ראשון", "דמעיקרא", "משמע"]) ∧
    (d + 1 = f → d < f) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourteenthCalledFirst
