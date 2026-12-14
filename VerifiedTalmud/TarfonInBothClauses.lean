import VerifiedTalmud.Catalog
/-! 14a:24–25. The first clause is assigned to Rabbi Tarfon and the last to the Rabbis. The flag marks Ravina’s reading in the name of Rava. Ravina is taken as the first of that name because he cites Rava. -/
namespace Talmud.TarfonInBothClauses
open Catalog

def paragraph24 : List String := ["אין", "דהא", "אמר", "ליה", "שמואל", "לרב", "יהודה", "שיננא", "שבוק", "מתניתין", "ותא", "אבתראי", "רישא", "רבי", "טרפון", "וסיפא", "רבנן"]
def paragraph25 : List String := ["רבינא", "משמיה", "דרבא", "אמר", "כולה", "רבי", "טרפון", "היא", "ומאי", "לא", "לזה", "ולא", "לזה", "לא", "לזה", "ולא", "לזה", "לפירות", "אלא", "דחד", "לזה", "ולזה", "לשוורים"]

def words : List String := paragraph24 ++ paragraph25
abbrev authors (allTarfon : Bool) : Nat := if allTarfon then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["לרב", "יהודה"]) else
  if p = «ravina-(i)» then decide ((words.drop 17).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["דרבא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 13).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 12).take 5 = ["רישא", "רבי", "טרפון", "וסיפא", "רבנן"]) ∧
    (authors false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 21).take 4 = ["כולה", "רבי", "טרפון", "היא"]) ∧
    (authors a = 1 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TarfonInBothClauses
