import VerifiedTalmud.Catalog
/-! 71b:7. In units of twelve months to a year, the lengths within Rabbi Yoḥanan’s ten-year figure but beyond Shmuel’s twelve months run from thirteen to 120. The calculation sets aside leap months. For a festival falling within twelve months, the interval to it fits both numerical bounds. Rav Ḥisda’s report uses the occasion of adornment as the marker. -/
namespace Talmud.ShmuelAndYohananOnTheDurationOfAVow
open Catalog

def words : List String := ["רבי", "יוסי", "אומר", "בעניות", "שלא", "נתן", "קצבה:", "וכמה", "קצבה", "אמר", "רב", "יהודה", "אמר", "שמואל", "י\"ב", "חדש", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "עשר", "שנים", "רב", "חסדא", "אמר", "אבימי", "רגל", "שכן", "בנות", "ישראל", "מתקשטות", "ברגל:"]

def shorter (months : Nat) := months ≤ 12
def longer (months : Nat) := months ≤ 10 * 12

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 16).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 25).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 7 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "י\"ב", "חדש"] ∧
     (words.drop 16).take 9 = ["רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "עשר", "שנים"]) ∧
    ((longer n ∧ ¬ shorter n) ↔ 13 ≤ n ∧ n ≤ 120) := by
  refine ⟨by decide, ?_⟩
  unfold shorter longer
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 25).take 10 = ["רב", "חסדא", "אמר", "אבימי", "רגל", "שכן", "בנות", "ישראל", "מתקשטות", "ברגל:"]) ∧
    (n ≤ 12 → shorter n ∧ longer n) := by
  refine ⟨by decide, ?_⟩
  unfold shorter longer
  omega

end Talmud.ShmuelAndYohananOnTheDurationOfAVow
