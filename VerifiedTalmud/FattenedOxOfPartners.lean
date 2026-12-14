import VerifiedTalmud.Catalog
/-! 34a:8–9. The flags mark that the owner fattened the ox and that its value rose. ר"ע is Rabbi Akiva, who makes the injured party a partner in the ox; the case is one where the owner fattened it. The flags are as before. If the owner fattened it, it would be obvious that the increase is his, and the clause would not need saying. -/
namespace Talmud.FattenedOxOfPartners
open Catalog

def paragraph8 : List String := ["לא", "כולה", "ר\"ע", "היא", "והכא", "במאי", "עסקינן", "כשפיטמו"]
def paragraph9 : List String := ["אי", "כשפיטמו", "אימא", "רישא", "שבח", "ועמד", "על", "ד'", "מאות", "זוז", "נותן", "לו", "כשעת", "הנזק", "אי", "כשפיטמו", "צריכא", "למימר"]

def words : List String := paragraph8 ++ paragraph9
abbrev paysAtDamage (fattened : Bool) (rose : Bool) : Bool := rose && !fattened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 4 = ["לא", "כולה", "ר\"ע", "היא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["לא", "כולה", "ר\"ע", "היא", "והכא", "במאי", "עסקינן", "כשפיטמו"]) ∧
    (paysAtDamage true r = false ∧ paysAtDamage false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 4 = ["אי", "כשפיטמו", "צריכא", "למימר"]) ∧
    (paysAtDamage f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FattenedOxOfPartners
