import VerifiedTalmud.Catalog
/-! 32a:2–3. Monetary cases are judged by three, capital cases by twenty-three. In monetary cases a majority of one suffices either way; in capital cases a majority of one suffices to acquit, but two are needed to convict. -/
namespace Talmud.CapitalCasesNeedTwentyThree
open Catalog

def paragraph2 : List String := ["מה", "בין", "דיני", "ממונות", "לדיני", "נפשות", "דיני", "ממונות", "בשלשה", "ודיני", "נפשות", "בעשרים", "ושלשה", "דיני", "ממונות", "פותחין", "בין", "לזכות", "בין", "לחובה", "ודיני", "נפשות", "פותחין", "לזכות", "ואין", "פותחין", "לחובה"]
def paragraph3 : List String := ["דיני", "ממונות", "מטין", "על", "פי", "אחד", "בין", "לזכות", "בין", "לחובה", "ודיני", "נפשות", "מטין", "על", "פי", "אחד", "לזכות", "ועל", "פי", "שנים", "לחובה"]

def words : List String := paragraph2 ++ paragraph3
abbrev judges (capital : Bool) : Nat := if capital then 23 else 3
abbrev convicts (capital : Bool) (majority : Nat) : Bool := if capital then 2 ≤ majority else 1 ≤ majority

theorem textualCase  :
    ((words.drop 6).take 7 = ["דיני", "ממונות", "בשלשה", "ודיני", "נפשות", "בעשרים", "ושלשה"]) ∧
    (judges false = 3 ∧ judges true = 23) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 4 = ["ועל", "פי", "שנים", "לחובה"]) ∧
    (convicts false 1 = true ∧ convicts true 1 = false ∧ convicts true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CapitalCasesNeedTwentyThree
