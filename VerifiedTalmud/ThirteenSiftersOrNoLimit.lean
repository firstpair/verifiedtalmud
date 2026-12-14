import VerifiedTalmud.Catalog
/-! 76b:10–11. The flag marks the view of Rabbi Shimon, the number the sifters. Rabbi Shimon ben Elazar says there were thirteen, one above the other. The flag and number are as above. Rabbi Shimon says they had no fixed number, so no count is the required one. Plain Rabbi Shimon in this mishna is taken to be Rabbi Shimon bar Yohai. -/
namespace Talmud.ThirteenSiftersOrNoLimit
open Catalog

def paragraph10 : List String := ["גמ׳", "תנו", "רבנן", "בדקה", "בגסה", "בדקה", "בגסה", "ר'", "שמעון", "בן", "אלעזר", "אומר", "שלש", "עשרה", "נפות", "היו", "במקדש", "זו", "למעלה", "מזו", "וזו", "למעלה", "מזו", "עליונה", "קולטת", "סובין", "תחתונה", "קולטת", "סולת:"]
def paragraph11 : List String := ["רבי", "שמעון", "אומר", "לא", "היה", "להן", "קצבה:", "תנו", "רבנן", "סולת", "ואפית", "אותה", "מלמד.", "שנקחת", "סולת"]

def words : List String := paragraph10 ++ paragraph11
abbrev siftersFixed (shimonView : Bool) (count : Nat) : Bool := !shimonView && (count == 13)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 8).take 4 = ["שמעון", "בן", "אלעזר", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 4 = ["רבי", "שמעון", "אומר", "לא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["שלש", "עשרה", "נפות", "היו", "במקדש"]) ∧
    (siftersFixed false 13 = true ∧ siftersFixed false 12 = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 4 = ["לא", "היה", "להן", "קצבה:"]) ∧
    (siftersFixed true 13 = false ∧ siftersFixed s 7 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThirteenSiftersOrNoLimit
