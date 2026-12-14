import VerifiedTalmud.Catalog
/-! 114a:2–3. A true flag marks a patch on top of a patch. Rabbi Aḥa bar Ḥanina, who went out in patched shoes, is identified with the catalog’s Rabbi Aḥa son of Rabbi Ḥanina. Rabbi Aḥa son of Rav Naḥman has no catalog entry. Each flag marks whether a reading concerns the outer cloak. The readings apply to different garments. -/
namespace Talmud.PatchedShoesAndStains
open Catalog

def paragraph2 : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "גנאי", "הוא", "לת\"ח", "שיצא", "במנעלים", "המטולאים", "לשוק", "והא", "רבי", "אחא", "בר", "חנינא", "נפיק", "אמר", "רבי", "אחא", "בריה", "דרב", "נחמן", "בטלאי", "על", "גב", "טלאי"]
def paragraph3 : List String := ["ואמר", "רבי", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "כל", "תלמיד", "חכם", "שנמצא", "רבב", "על", "בגדו", "חייב", "מיתה", "שנאמר", "(משלי", "ח,", "לו)", "כל", "משנאי", "אהבו", "מות", "אל", "תקרי", "משנאי", "אלא", "משניאי", "רבינא", "אמר", "רבד", "איתמר", "ולא", "פליגי", "הא", "בגלימא", "הא", "בלבושא"]

def words : List String := paragraph2 ++ paragraph3
abbrev disgrace (doublePatch : Bool) := doublePatch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 17).take 3 = ["אחא", "בר", "חנינא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 27).take 4 = ["בטלאי", "על", "גב", "טלאי"]) ∧
    (disgrace p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 65).take 6 = ["ולא", "פליגי", "הא", "בגלימא", "הא", "בלבושא"]) ∧
    ((a = true ∧ b = false) → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PatchedShoesAndStains
