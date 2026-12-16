import VerifiedTalmud.Catalog
/-! 137b:10–11. The Torah level supplies no fixed numerical floor here. The rabbinic minimum is one sixtieth. This tests quantity alone. The same minimum is applied abroad. The distinction concerns which source supplies it. -/
namespace Talmud.TheSixtiethAtHomeAndAbroad
open Catalog

def paragraph10 : List String := ["פאה", "בששים", "והתנן", "אלו", "דברים", "שאין", "להן", "שיעור", "הפאה", "והבכורים", "והראיון", "דאורייתא", "אין", "לה", "שיעור", "דרבנן", "בששים"]
def paragraph11 : List String := ["מאי", "קמ\"ל", "תנינא", "אין", "פוחתין", "לפאה", "מששים", "אע\"פ", "שאמרו", "הפאה", "אין", "לה", "שיעור", "התם", "בארץ", "הכא", "בחו\"ל"]

def words : List String := paragraph10 ++ paragraph11
abbrev minimum408 (rabbinic : Bool) (harvest left : Nat) := rabbinic = true → harvest ≤ 60 * left
abbrev source408 (abroad : Bool) := if abroad then "reported teaching" else "mishna"

theorem textualCase (n k : Nat) :
    ((words.drop 11).take 6 = ["דאורייתא", "אין", "לה", "שיעור", "דרבנן", "בששים"]) ∧
    (minimum408 false (60*n) k ∧ (minimum408 true (60*n) k ↔ n ≤ k)) := by
  refine ⟨by decide, ?_⟩
  simp [minimum408] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 20).take 4 = ["אין", "פוחתין", "לפאה", "מששים"] ∧
     (words.drop 30).take 4 = ["התם", "בארץ", "הכא", "בחו\"ל"]) ∧
    (source408 true ≠ source408 false ∧ minimum408 true (60*n) n) := by
  refine ⟨by decide, ?_⟩
  simp [minimum408, source408]

end Talmud.TheSixtiethAtHomeAndAbroad
