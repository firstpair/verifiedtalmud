import VerifiedTalmud.Catalog
/-! 107a:5–6. The flag marks a separate liability for offering up outside what is burned outside. Such a liability adds one case to any count. The mishna lists thirty-six karet cases; a second offering-up liability would make them thirty-seven. Rav Beivai is not linked because the catalog merges him with the Second Temple Ben Bevai. -/
namespace Talmud.KaretForOfferingUpOutside
open Catalog

def paragraph5 : List String := ["ר'", "יוחנן", "אמר", "אתיא", "הבאה", "הבאה", "מה", "להלן", "מוקטרי", "חוץ", "אף", "כאן", "מוקטרי", "חוץ"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "ביבי", "הא", "דתנן", "שלשים", "ושש", "כריתות", "בתורה", "תלתין", "ושב", "הויין", "דאיכא", "המעלה", "והמעלה", "קשיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev karetCount (listed : Nat) (separateOutsideBurning : Bool) : Nat := if separateOutsideBurning then listed + 1 else listed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["מה", "להלן", "מוקטרי", "חוץ", "אף", "כאן", "מוקטרי", "חוץ"]) ∧
    (karetCount n true = n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [karetCount]

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 7 = ["שלשים", "ושש", "כריתות", "בתורה", "תלתין", "ושב", "הויין"]) ∧
    (n = 36 → karetCount n true = 37) := by
  refine ⟨by decide, ?_⟩
  intro h; subst h; decide

end Talmud.KaretForOfferingUpOutside
