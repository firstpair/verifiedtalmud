import VerifiedTalmud.Catalog
/-! 27a:2–3. The first flag marks a priest or Levite, the second a time after the Jubilee. Israelites redeem only until the Jubilee; priests and Levites redeem always. The flags mark the Jubilee Year itself, Shmuel’s view, and a priest or Levite. For Shmuel an Israelite’s consecration in the Jubilee Year does not take effect, so the mishna teaches that a priest’s or Levite’s does; for Rav the Israelite’s takes effect too. -/
namespace Talmud.PriestsConsecrateInTheJubilee
open Catalog

def paragraph2 : List String := ["הכהנים", "והלוים", "מקדישין", "לעולם", "וכו':", "בשלמא", "גואלין", "אצטריך", "לאפוקי", "מדישראל", "דלא", "פרקי", "אלא", "עד", "יובל", "קא", "משמע", "לן", "דכהנים", "ולוים", "גואלין", "לעולם", "אלא", "מקדישין", "מאי", "איריא", "כהנים", "ולוים", "אפי'", "ישראל", "נמי"]
def paragraph3 : List String := ["וכי", "תימא", "בשנת", "היובל", "עצמה", "הניחא", "לשמואל", "דאמר", "בשנת", "היובל", "עצמה", "לא", "קדשה", "קמ\"ל", "דכהנים", "ולוים", "מקדישין", "לעולם", "אלא", "לרב", "מאי", "איריא", "כהנים", "ולוים", "אפי'", "ישראל", "נמי"]

def words : List String := paragraph2 ++ paragraph3
abbrev consecrates (jubileeYear shmuelView priestOrLevite : Bool) := !jubileeYear || priestOrLevite || !shmuelView
abbrev redeems (priestOrLevite afterJubilee : Bool) := priestOrLevite || !afterJubilee

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 36).take 3 = ["הניחא", "לשמואל", "דאמר"]) else
  if p = «rav» then decide ((words.drop 49).take 3 = ["אלא", "לרב", "מאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 4 = ["דכהנים", "ולוים", "גואלין", "לעולם"]) ∧
    (redeems true a = true ∧ redeems false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 5 = ["בשנת", "היובל", "עצמה", "לא", "קדשה"]) ∧
    (consecrates true true false = false ∧ consecrates true true true = true ∧ consecrates true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsConsecrateInTheJubilee
