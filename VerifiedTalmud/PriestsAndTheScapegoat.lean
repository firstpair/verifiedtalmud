import VerifiedTalmud.Catalog
/-! 13b:15–16. The first flag marks Rabbi Shimon’s view, the second other transgressions. Rava says it is Rabbi Shimon, for whom the scapegoat never atones for priests. Rabbi Shimon is Rabbi Shimon bar Yoḥai. The flags are as before. On Rabbi Yehuda’s view priests do find atonement through the scapegoat for other transgressions. -/
namespace Talmud.PriestsAndTheScapegoat
open Catalog

def paragraph15 : List String := ["מאן", "תנא", "אמר", "ר'", "ירמיה", "דלא", "כר'", "יהודה", "דאי", "ר'", "יהודה", "האמר", "כהנים", "יש", "להן", "כפרה", "בשעיר", "המשתלח", "ומני", "רבא", "אמר", "ר'", "שמעון", "היא", "דאמר", "כהנים", "אין", "להם", "כפרה", "בשעיר", "המשתלח"]
def paragraph16 : List String := ["אביי", "אמר", "אפי'", "תימא", "ר'", "יהודה", "הכי", "קאמר", "מעתה", "אין", "להם", "כפרה", "בטומאת", "מקדש", "וקדשיו", "כשהוא", "אומר", "יכפר", "על", "הכהנים", "מצינו", "שיש", "להן", "כפרה", "בשאר", "עבירות", "וכמו", "דמצינו", "שיש", "להן", "כפרה", "בשאר", "עבירות", "כך", "יש", "להן", "כפרה"]

def words : List String := paragraph15 ++ paragraph16
abbrev priestsAtonedByGoat (followsShimon otherSins : Bool) : Bool := !followsShimon && otherSins

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 3 = ["אמר", "ר'", "ירמיה"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["רבא", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 21).take 3 = ["ר'", "שמעון", "היא"]) else
  if p = «abaye» then decide ((words.drop 31).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 10 = ["ר'", "שמעון", "היא", "דאמר", "כהנים", "אין", "להם", "כפרה", "בשעיר", "המשתלח"]) ∧
    (priestsAtonedByGoat true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 51).take 6 = ["מצינו", "שיש", "להן", "כפרה", "בשאר", "עבירות"]) ∧
    (priestsAtonedByGoat false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PriestsAndTheScapegoat
