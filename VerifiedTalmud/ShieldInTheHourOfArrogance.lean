import VerifiedTalmud.Catalog
/-! 65a:5–6. The flags mark passing a shield over oneself and a time of arrogance, such as drunkenness. Troubles are sealed off only for restraint at such a time. The verse about the passing streams shows afik means passing over; without the shield there is nothing to seal. -/
namespace Talmud.ShieldInTheHourOfArrogance
open Catalog

def paragraph5 : List String := ["א\"ר", "חנינא", "כל", "המפיק", "מגן", "בשעת", "גאוה", "סוגרין", "וחותמין", "צרות", "בעדו", "שנאמר", "(איוב", "מא,", "ז)", "גאוה", "אפיקי", "מגנים", "סגור", "חותם", "צר"]
def paragraph6 : List String := ["מאי", "משמע", "דהאי", "אפיק", "לישנא", "דעבורי", "הוא", "דכתיב", "(איוב", "ו,", "טו)", "אחי", "בגדו", "כמו", "נחל", "כאפיק", "נחלים", "יעבורו"]

def words : List String := paragraph5 ++ paragraph6
abbrev troublesSealed (passesShield inArrogance : Bool) : Bool := passesShield && inArrogance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 3 = ["חנינא", "כל", "המפיק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 9 = ["כל", "המפיק", "מגן", "בשעת", "גאוה", "סוגרין", "וחותמין", "צרות", "בעדו"]) ∧
    (troublesSealed true true = true ∧ troublesSealed s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 23).take 5 = ["דהאי", "אפיק", "לישנא", "דעבורי", "הוא"]) ∧
    (troublesSealed false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShieldInTheHourOfArrogance
