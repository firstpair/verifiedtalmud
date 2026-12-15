import VerifiedTalmud.Catalog
/-! 92b:1–2. For these communal goats, model the elders as representing those who receive atonement. True selects the High Priest acting in that office. Rav Sheshet challenges assigning the act to the High Priest under Rabbi Shimon’s ownership condition. Test that condition alone. -/
namespace Talmud.SheshetTestsTheOwners
open Catalog

def paragraph1 : List String := ["ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה", "באהרן", "אלא", "בזקנים"]
def paragraph2 : List String := ["אמר", "רב", "ששת", "ותסברא", "דהך", "קמייתא", "מתרצתא", "היא", "הא", "אמר", "ר'", "שמעון", "סמיכה", "בבעלים", "בעינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev owner (priest : Bool) := !priest
abbrev admissible (ownersOnly priest : Bool) := !ownersOnly || owner priest

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 6).take 1 = ["באהרן"]) else
  if p = «rav-sheshet» then decide ((words.drop 10).take 2 = ["רב", "ששת"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה", "באהרן", "אלא", "בזקנים"]) ∧
    (admissible true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["אמר", "רב", "ששת", "ותסברא"] ∧
     (words.drop 17).take 7 = ["הא", "אמר", "ר'", "שמעון", "סמיכה", "בבעלים", "בעינן"]) ∧
    (admissible o true ≠ admissible o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SheshetTestsTheOwners
