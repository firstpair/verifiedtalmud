import VerifiedTalmud.Catalog
/-! 80a:1–2. The first flag marks a question of lineage (otherwise teruma), the second Rabbi Yohanan’s view. The first view relies on the proof only for teruma; Rabbi Yohanan relies on it even for lineage. Rabbi Hiyya bar Abba reports in Rabbi Yohanan’s name that the court flogs, and stones and burns, on presumptive status, but does not burn teruma on it; two of the three listed matters rely on presumption. -/
namespace Talmud.YohananOnPresumptiveStatus
open Catalog

def paragraph1 : List String := ["לא", "שנו", "אלא", "בקדשי", "הגבול", "אבל", "ביוחסין", "לא", "ורבי", "יוחנן", "אמר", "אפילו", "ביוחסין"]
def paragraph2 : List String := ["ואזדא", "רבי", "יוחנן", "לטעמיה", "דא\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מלקין", "על", "החזקות", "סוקלין", "ושורפין", "על", "החזקות", "ואין", "שורפין", "תרומה", "על", "החזקות"]

def words : List String := paragraph1 ++ paragraph2
abbrev reliedUpon (lineage yohanan : Bool) := !lineage || yohanan
abbrev actsOnPresumption : List (String × Bool) := [("flogging", true), ("stoning and burning", true), ("burning teruma", false)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 18).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 8).take 5 = ["ורבי", "יוחנן", "אמר", "אפילו", "ביוחסין"]) ∧
    (reliedUpon false y = true ∧ reliedUpon true false = false ∧ reliedUpon true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 30).take 5 = ["ואין", "שורפין", "תרומה", "על", "החזקות"]) ∧
    ((actsOnPresumption.filter (·.2)).length = 2 ∧ actsOnPresumption.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananOnPresumptiveStatus
