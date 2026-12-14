import VerifiedTalmud.Catalog
/-! 93a:5. A true flag marks a partition. Without one the baraita requires a distance of four cubits. The flags record a lenient effect and a stringent effect. The baraita states both for vineyard partitions. -/
namespace Talmud.VineyardPartitionBothWays
open Catalog

def words : List String := ["שלח", "ליה", "רבא", "לאביי", "ביד", "רב", "שמעיה", "בר", "זעירא", "ולא", "מצינו", "מחיצה", "לאיסור", "והתניא", "יש", "במחיצות", "הכרם", "להקל", "ולהחמיר", "כיצד", "כרם", "הנטוע", "עד", "עיקר", "מחיצה", "זורע", "מעיקר", "מחיצה", "ואילך", "שאילו", "אין", "שם", "מחיצה", "מרחיק", "ד\"א", "וזורע", "וזה", "הוא", "מחיצות", "הכרם", "להקל"]

abbrev mustDistance (partition : Bool) := !partition
abbrev effects (lenient strict : Bool) := lenient || strict

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  if p = «rav-shemaya-b-zeeira» then decide ((words.drop 6).take 3 = ["שמעיה", "בר", "זעירא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shemaya-b-zeeira» = true ∧
     (words.drop 25).take 4 = ["זורע", "מעיקר", "מחיצה", "ואילך"]) ∧
    (mustDistance p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shemaya-b-zeeira» = true ∧
     (words.drop 9).take 4 = ["ולא", "מצינו", "מחיצה", "לאיסור"] ∧
     (words.drop 14).take 5 = ["יש", "במחיצות", "הכרם", "להקל", "ולהחמיר"]) ∧
    (effects l s = true ↔ l = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.VineyardPartitionBothWays
