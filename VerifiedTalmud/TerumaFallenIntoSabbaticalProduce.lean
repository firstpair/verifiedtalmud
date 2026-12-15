import VerifiedTalmud.Catalog
/-! 26a:13–15. A se’a of teruma that fell into a hundred se’a of Sabbatical produce is removed and the rest is permitted; with less, all must rot. The number is the se’a of Sabbatical produce. Why not sell the mixture to a priest? Because priests were suspected of disregarding the Sabbatical Year. The flag is that priests are suspected. Rav Ḥiyya is left unnamed: the catalog spelling רב חייא leads to the Tanna Rabbi Ḥiyya. -/
namespace Talmud.TerumaFallenIntoSabbaticalProduce
open Catalog

def paragraph13 : List String := ["(דתנן)", "סאה", "תרומה", "שנפלה", "למאה", "סאין", "של", "שביעית", "תעלה", "פחות", "מיכן", "ירקבו"]
def paragraph14 : List String := ["והוינן", "בה", "אמאי", "ירקבו", "ימכרנו", "לכהן", "בדמי", "תרומה", "חוץ", "מדמי", "אותה", "סאה"]
def paragraph15 : List String := ["ואמר", "רב", "חייא", "משמיה", "דעולא", "זאת", "אומרת", "נחשדו", "כהנים", "אשביעית"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mustRot (sabbaticalSeahs : Nat) (priestsSuspected : Bool) : Bool := !decide (100 ≤ sabbaticalSeahs) && priestsSuspected

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 28).take 1 = ["דעולא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 1).take 11 = ["סאה", "תרומה", "שנפלה", "למאה", "סאין", "של", "שביעית", "תעלה", "פחות", "מיכן", "ירקבו"]) ∧
    (mustRot n true = true ↔ n < 100) := by
  refine ⟨by decide, ?_⟩
  simp [mustRot] <;> omega

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 29).take 5 = ["זאת", "אומרת", "נחשדו", "כהנים", "אשביעית"]) ∧
    (mustRot 50 s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TerumaFallenIntoSabbaticalProduce
