import VerifiedTalmud.Catalog
/-! 123b:9–11. The flag marks that the hide has been flayed completely. Rabbi Shimon, in whose name the rule is given, appears only in abbreviation. The flag marks the hide on the neck, following the view assigned to Rabbi Yoḥanan ben Nuri. -/
namespace Talmud.FlayedHideAsConnection
open Catalog

def paragraph9 : List String := ["ת\"ש", "רבי", "דוסתאי", "בן", "יהודה", "משום", "ר\"ש", "אומר", "המפשיט", "בשרצים", "חבור", "עד", "שיפשיט", "את", "כולו"]
def paragraph10 : List String := ["הא", "בגמל", "אינו", "חבור"]
def paragraph11 : List String := ["לא", "תימא", "הא", "בגמל", "אינו", "חבור", "אלא", "אימא", "בעור", "שעל", "הצואר", "אינו", "חבור", "ור'", "יוחנן", "בן", "נורי", "היא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev connected (fullyFlayed : Bool) := !fullyFlayed
abbrev camelHide (onTheNeck : Bool) := !onTheNeck

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dostai-b-yehuda» then decide ((words.drop 1).take 4 = ["רבי", "דוסתאי", "בן", "יהודה"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 33).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-dostai-b-yehuda» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 8).take 7 = ["המפשיט", "בשרצים", "חבור", "עד", "שיפשיט", "את", "כולו"]) ∧
    (connected f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-dostai-b-yehuda» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 27).take 5 = ["בעור", "שעל", "הצואר", "אינו", "חבור"]) ∧
    (camelHide n = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FlayedHideAsConnection
