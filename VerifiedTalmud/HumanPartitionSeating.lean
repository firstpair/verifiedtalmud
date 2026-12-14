import VerifiedTalmud.Catalog
/-! 43b:17–18. The flag records that a partition of people was formed for him. Number the rows from the front and assume each sage sat in the row directly behind the one before him. -/
namespace Talmud.HumanPartitionSeating
open Catalog

def paragraph17 : List String := ["אמר", "לו", "עשה", "לו", "מחיצה", "של", "בני", "אדם", "ויכנס"]
def paragraph18 : List String := ["יתיב", "רב", "נחמן", "בר", "יצחק", "אחוריה", "דרבא", "ויתיב", "רבא", "קמיה", "דרב", "נחמן", "א\"ל", "רב", "נחמן", "בר", "יצחק", "לרבא", "מאי", "קא", "מבעיא", "ליה", "לרב", "חסדא"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayEnter (partition : Bool) := partition

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 11).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["אחוריה", "דרבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 3 = ["קמיה", "דרב", "נחמן"]) else
  if p = «rav-chisda» then decide ((words.drop 32).take 1 = ["חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 7 = ["עשה", "לו", "מחיצה", "של", "בני", "אדם", "ויכנס"]) ∧
    (mayEnter p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (x y z : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 12 = ["יתיב", "רב", "נחמן", "בר", "יצחק", "אחוריה", "דרבא", "ויתיב", "רבא", "קמיה", "דרב", "נחמן"]) ∧
    (x + 1 = y → y + 1 = z → z = x + 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HumanPartitionSeating
