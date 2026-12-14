import VerifiedTalmud.Catalog
/-! 23a:15. Each side has someone who agrees with it: Rabbi Elazar ben Azarya with Rabbi Shimon, the Rabbis with Rabbi Yehuda. Agreement settles the matter only when the other side has none. On his own view, which follows Rabbi Shimon; the agreement of Rabbi Elazar ben Azarya is an added reason only. -/
namespace Talmud.SupportOnBothSides
open Catalog

def words : List String := ["אמר", "רבא", "אמר", "רב", "נחמן", "אמר", "שמואל", "ואמרי", "לה", "אמר", "רב", "נחמן", "לחודיה", "הלכה", "כר'", "שמעון", "שהרי", "רבי", "אלעזר", "בן", "עזריה", "מודה", "לו", "אמר", "ליה", "רבא", "לרב", "נחמן", "ולימא", "מר", "הלכה", "כר'", "יהודה", "שהרי", "חכמים", "מודים", "לו", "א\"ל", "אנא", "כר'", "שמעון", "ס\"ל", "ועוד", "שהרי", "רבי", "אלעזר", "בן", "עזריה", "מודה", "לו:"]

abbrev decides (supportForShimon supportForYehuda : Bool) := supportForShimon && !supportForYehuda
abbrev ruling (ownView support : Bool) := ownView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 5 = ["אמר", "רבא", "אמר", "רב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 4 = ["רב", "נחמן", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 3 = ["אמר", "שמואל", "ואמרי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 4 = ["שמעון", "שהרי", "רבי", "אלעזר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 18).take 4 = ["אלעזר", "בן", "עזריה", "מודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 3 = ["יהודה", "שהרי", "חכמים"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 3 = ["ולימא", "מר", "הלכה"]) ∧
    (decides true y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 7 = ["ועוד", "שהרי", "רבי", "אלעזר", "בן", "עזריה", "מודה"]) ∧
    (ruling true s = true ∧ ruling false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SupportOnBothSides
