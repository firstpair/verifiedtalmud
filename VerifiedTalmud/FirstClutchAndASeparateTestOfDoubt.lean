import VerifiedTalmud.Catalog
/-! 58a:13–14. Rabbi Yehoshua is named at 58a:12. Isolate the ground of exclusion arising from eggs already present when the bird becomes a tereifa. The anonymous ruling concerns a separate doubtful case. Compare completion of twelve months for a male with birth for a female across two animals. -/
namespace Talmud.FirstClutchAndASeparateTestOfDoubt
open Catalog

def paragraph13 : List String := ["ומודים", "ודאי", "בביצת", "טריפה", "שאסורה", "בדשיחלא", "קמא", "מאי", "טעמא", "גופה", "היא"]
def paragraph14 : List String := ["והלכתא", "בזכר", "כל", "שנים", "עשר", "חדש", "בנקבה", "כל", "שאינה", "יולדת"]

def words : List String := paragraph13 ++ paragraph14
def context58ap12 : List String := ["להודיעך", "כחו", "דרבי", "יהושע", "וליפלגו", "בהדיוט", "להודיעך", "כחו", "דרבי", "אליעזר", "כח", "דהיתירא", "עדיף", "ליה"]
abbrev excluded1998 (present maternal : Bool) := present && maternal
abbrev cleared1998 (female elapsed birth : Bool) := if female then birth else elapsed
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context58ap12.drop 2).take 2 = ["דרבי", "יהושע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 6 = ["בדשיחלא", "קמא", "מאי", "טעמא", "גופה", "היא"]) ∧
    (excluded1998 p true ≠ excluded1998 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 11).take 10 = ["והלכתא", "בזכר", "כל", "שנים", "עשר", "חדש", "בנקבה", "כל", "שאינה", "יולדת"]) ∧
    (cleared1998 true e b ≠ cleared1998 false e b ↔ e ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

end Talmud.FirstClutchAndASeparateTestOfDoubt
