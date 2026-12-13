import VerifiedTalmud.Catalog
/-! 38a:5 and Chullin 120b:14. Compare the two reports word for word from date honey through the exemption. -/
namespace Talmud.JuiceParallel
open Catalog

def ber : List String := ["דבש", "תמרים", "ויין", "תפוחים", "וחומץ", "ספוניות", "ושאר", "מי", "פירות", "של", "תרומה", "רבי", "אליעזר", "מחייב", "קרן", "וחומש", "ורבי", "יהושע", "פוטר"]
def hul : List String := ["דבש", "תמרים", "ויין", "תפוחים", "וחומץ", "סיתווניות", "ושאר", "מיני", "פירות", "של", "תרומה", "רבי", "אליעזר", "מחייב", "קרן", "וחומש", "ור'", "יהושע", "פוטר"]

def outcome (s : List String) (p : Person) : List String :=
  if p = «rabbi-eliezer-b-hyrcanus» ∧ s[12]? = some "אליעזר" then (s.drop 13).take 3
  else if p = «rabbi-yehoshua-b-hananyah» ∧ s[17]? = some "יהושע" then s.drop 18 else []
theorem variants : ((List.range ber.length).filter (fun i => ber[i]? != hul[i]?)) = [5,7,16] ∧
    outcome ber «rabbi-eliezer-b-hyrcanus» = ["מחייב","קרן","וחומש"] ∧ outcome ber «rabbi-yehoshua-b-hananyah» = ["פוטר"] := by decide
theorem stable (p : Person) : outcome ber p = outcome hul p ∧ (outcome hul p ≠ [] ↔ p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-yehoshua-b-hananyah») := by
  simp [outcome,ber,hul]; split <;> simp_all

end Talmud.JuiceParallel
