import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 59a:1–3. The first flag marks a capital case, the second the court at Rebbi’s house. Monetary and purity cases start from the greatest, capital cases from the side. At Rebbi’s house every count began from the side, so even a monetary vote did not start with the greatest. -/
namespace Talmud.CountedFromTheSideAtRebbis
open Catalog

def paragraph1 : List String := ["אנא", "הואי", "במניינא", "דבי", "רבי", "ומינאי", "דידי", "מנו", "ברישא"]
def paragraph2 : List String := ["והאנן", "תנן", "דיני", "ממונות", "והטהרות", "והטומאות", "מתחילין", "מן", "הגדול", "ודיני", "נפשות", "מתחילין", "מן", "הצד"]
def paragraph3 : List String := ["אמר", "רבה", "בריה", "דרבא", "ואיתימא", "ר'", "הילל", "בריה", "דר'", "וולס", "שאני", "מנינא", "דבי", "רבי", "דכולהו", "מנינייהו", "מן", "הצד", "הוו", "מתחילין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev startsFromGreatest (capitalCase rebbisHouse : Bool) : Bool := !capitalCase && !rebbisHouse

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 34).take 3 = ["מנינא", "דבי", "רבי"]) else
  if p = «rabbi-hillel-b-rabbi-valles» then decide ((words.drop 29).take 2 = ["הילל", "בריה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav» then decide ((paragraph1.drop 0).take 2 = ["אנא", "הואי"]) else
  if p = «rabba-son-of-rava» then decide ((paragraph3.drop 1).take 3 = ["רבה", "בריה", "דרבא"]) else
  false

theorem textualCase (c r : Bool) :
    (participant «rav» = true ∧
     participant «rabba-son-of-rava» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 18).take 5 = ["ודיני", "נפשות", "מתחילין", "מן", "הצד"]) ∧
    (startsFromGreatest c r = true ↔ c = false ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (c : Bool) :
    (participant «rav» = true ∧
     participant «rabba-son-of-rava» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 37).take 6 = ["דכולהו", "מנינייהו", "מן", "הצד", "הוו", "מתחילין"]) ∧
    (startsFromGreatest c true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CountedFromTheSideAtRebbis
