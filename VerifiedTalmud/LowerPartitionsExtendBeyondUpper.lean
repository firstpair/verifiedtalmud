import VerifiedTalmud.Catalog
/-! 79a:4–5. The flag marks that the lower partitions extend beyond the upper ones, so the falling bill is guarded. Then she is divorced. Rabbi Elazar citing Rabbi Oshaya, and Ulla citing Rabbi Yoḥanan, give the same explanation; Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.LowerPartitionsExtendBeyondUpper
open Catalog

def paragraph4 : List String := ["הוא", "מלמעלה:", "והא", "לא", "מינטר", "א\"ר", "יהודה", "אמר", "שמואל", "כגון", "שהיו", "מחיצות", "התחתונות", "עודפות", "על", "העליונות"]
def paragraph5 : List String := ["וכן", "אמר", "רבי", "אלעזר", "א\"ר", "אושעיא", "כגון", "שהיו", "מחיצות", "התחתונות", "עודפות", "על", "העליונות", "וכן", "אמר", "עולא", "א\"ר", "יוחנן", "כגון", "שהיו", "מחיצות", "התחתונות", "עודפות", "על", "העליונות"]

def words : List String := paragraph4 ++ paragraph5
abbrev divorced (lowerExtend : Bool) : Bool := lowerExtend

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 19).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 21).take 1 = ["אושעיא"]) else
  if p = «ulla» then decide ((words.drop 31).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 1 = ["יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 11 = ["א\"ר", "יהודה", "אמר", "שמואל", "כגון", "שהיו", "מחיצות", "התחתונות", "עודפות", "על", "העליונות"]) ∧
    (divorced true = true ∧ divorced e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 7 = ["וכן", "אמר", "רבי", "אלעזר", "א\"ר", "אושעיא", "כגון"]) ∧
    (divorced true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LowerPartitionsExtendBeyondUpper
