import VerifiedTalmud.Catalog
/-! 36b:20. Rabbi Yirmeya bar Abba is unsure whether it comes from Rav or from Shmuel. Only the first link is modeled. The second flag marks that an expert is available. -/
namespace Talmud.ThreePermitFirstborn
open Catalog

def words : List String := ["א\"ר", "יהודה", "א\"ר", "ירמיה", "בר", "אבא", "ספק", "משמיה", "דרב", "ספק", "משמי", "דשמואל", "ג'", "מתירין", "את", "הבכור", "במקום", "שאין", "מומחה", "מאי", "קמ\"ל", "תנינא", "הרי", "זה", "ישחט", "על", "פי", "ג'", "בני", "הכנסת"]

abbrev citedFrom (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav-yirmeyah-b-abba» else none
abbrev mayPermit (three expertAvailable : Bool) := three && !expertAvailable

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 3).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 7 = ["ירמיה", "בר", "אבא", "ספק", "משמיה", "דרב", "ספק"]) ∧
    (citedFrom «rav-yehudah-b-yechezkel» = some «rav-yirmeyah-b-abba») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 3 = ["במקום", "שאין", "מומחה"]) ∧
    (mayPermit true x = true ↔ x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ThreePermitFirstborn
