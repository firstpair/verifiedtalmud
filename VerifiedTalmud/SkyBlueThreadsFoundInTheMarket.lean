import VerifiedTalmud.Catalog
/-! 96b:9–11. The first flag marks strips of dyed wool, the second twisted threads, the third threads cut to length. Rabbi Elazar rules that strips are unfit, since they were dyed for a cloak; threads are fit, and the Gemara narrows this to twisted threads. The flags are as before. Twisted threads might be for the hem of a cloak, so the ruling concerns threads cut to length: people do not go to that much trouble except for ritual fringes. -/
namespace Talmud.SkyBlueThreadsFoundInTheMarket
open Catalog

def paragraph9 : List String := ["א\"ר", "אלעזר", "המוצא", "תכלת", "בשוק", "לשונות", "פסולות", "חוטין", "כשרין"]
def paragraph10 : List String := ["מאי", "שנא", "לשונות", "דאמר", "אדעתא", "דגלימא", "צבעינהו", "חוטין", "נמי", "נימא", "אדעתא", "דגלימא", "טוינהי", "בשזורים"]
def paragraph11 : List String := ["שזורים", "נמי", "נימא", "אדעתא", "דשיפתא", "דגלימא", "עייפינהו", "במופסקין", "דכולי", "האי", "ודאי", "לא", "טרחי", "אינשי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev fit (strips twisted cut : Bool) : Bool := !strips && twisted && cut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase (t c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 4 = ["לשונות", "פסולות", "חוטין", "כשרין"]) ∧
    (fit true t c = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 30).take 7 = ["במופסקין", "דכולי", "האי", "ודאי", "לא", "טרחי", "אינשי"]) ∧
    (fit false true true = true ∧ fit false true false = false ∧ fit false false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SkyBlueThreadsFoundInTheMarket
