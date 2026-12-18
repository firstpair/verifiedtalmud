import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5a:2–4. The flags mark that the public needs the cisterns and that the work is only cleaning out. Rabbi Ya’akov in the name of Rabbi Yoḥanan: when the public needs them even digging is permitted. Rabbi Ya’akov is left unnamed: the plain name does not settle which one. Same flags. The baraita that forbids digging speaks of cisterns the public does not need; only work that is neither needed nor mere cleaning is excluded. -/
namespace Talmud.DiggingCisternsForThePublic
open Catalog

def paragraph2 : List String := ["אמר", "ר'", "יעקב", "אמר", "ר'", "יוחנן", "לא", "שנו", "אלא", "שאין", "רבים", "צריכין", "להם", "אבל", "רבים", "צריכין", "להם", "אפילו", "חפירה", "מותר"]
def paragraph3 : List String := ["וכי", "רבים", "צריכין", "להם", "מי", "שרי", "והתניא", "חוטטין", "בורות", "שיחין", "ומערות", "של", "יחיד", "ואין", "צריך", "לומר", "של", "רבים", "ואין", "חופרין", "בורות", "שיחין", "ומערות", "של", "רבים", "ואין", "צריך", "לומר", "של", "יחיד", "מאי", "לאו", "בשרבים", "צריכין", "להם"]
def paragraph4 : List String := ["לא", "בשאין", "רבים", "צריכין", "להם"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayDig (publicNeeds cleaningOnly : Bool) : Bool := cleaningOnly || publicNeeds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-moed-katan-5a» then decide ((paragraph2.drop 1).take 2 = ["ר'", "יעקב"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rabbi-yaakov-moed-katan-5a» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["אבל", "רבים", "צריכין", "להם", "אפילו", "חפירה", "מותר"]) ∧
    (mayDig p false = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p c : Bool) :
    (participant «rabbi-yaakov-moed-katan-5a» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 5 = ["לא", "בשאין", "רבים", "צריכין", "להם"]) ∧
    (mayDig p c = false → p = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.DiggingCisternsForThePublic
