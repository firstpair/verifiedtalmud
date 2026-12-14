import VerifiedTalmud.Catalog
/-! 57a:15–16. The first flag selects Rabbi Akiva. The second distinguishes the meal offering of libations from the shewbread. The following question objects that the libation offering is kneaded with oil, a fruit juice. The model records the two inclusions only. -/
namespace Talmud.LeaveningInclusions
open Catalog

def paragraph15 : List String := ["והשתא", "דנפקא", "ליה", "מכל", "המנחה", "אשר", "תקריבו", "(לה')", "למה", "לי", "מיבעי", "ליה", "לכדתניא", "אשר", "תקריבו", "לרבות", "מנחת", "נסכים", "לחימוץ", "דברי", "רבי", "יוסי", "הגלילי", "רבי", "עקיבא", "אומר", "לרבות", "לחם", "הפנים", "לחימוץ"]
def paragraph16 : List String := ["מנחת", "נסכים", "מי", "פירות", "הם"]

def words : List String := paragraph15 ++ paragraph16
abbrev included (akiva libation : Bool) := if akiva then !libation else libation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 21).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 24).take 1 = ["עקיבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 4 = ["לרבות", "מנחת", "נסכים", "לחימוץ"]) ∧
    (included false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 7 = ["רבי", "עקיבא", "אומר", "לרבות", "לחם", "הפנים", "לחימוץ"] ∧
     (words.drop 30).take 5 = ["מנחת", "נסכים", "מי", "פירות", "הם"]) ∧
    (included true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LeaveningInclusions
