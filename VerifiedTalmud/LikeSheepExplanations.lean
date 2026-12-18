import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18a:13–14. Count the local rendering, Reish Lakish’s and the one Rav Yehuda reports from Shmuel once each. Let n be the number who pass and g the number of glances in the statement transmitted from Rabbi Yoḥanan. -/
namespace Talmud.LikeSheepExplanations
open Catalog

def paragraph13 : List String := ["בר\"ה", "כל", "באי", "העולם", "עוברין", "לפניו", "כבני", "מרון:", "מאי", "כבני", "מרון", "הכא", "תרגימו", "כבני", "אמרנא", "ריש", "לקיש", "אמר", "כמעלות", "בית", "מרון", "(אמר)", "רב", "יהודה", "אמר", "שמואל", "כחיילות", "של", "בית", "דוד"]
def paragraph14 : List String := ["אמר", "רבב\"ח", "א\"ר", "יוחנן", "וכולן", "נסקרין", "בסקירה", "אחת", "אמר", "ר\"נ", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "(תהלים", "לג,", "טו)", "היוצר", "יחד", "לבם", "המבין", "אל", "כל", "מעשיהם", "מאי", "קאמר", "אילימא", "ה\"ק", "דברנהו", "לכולי", "עלמא", "ומייחד", "לבייהו", "כהדדי", "והא", "קא", "חזינן", "דלאו", "הכי", "הוא", "אלא", "לאו", "הכי", "קאמר", "היוצר", "רואה", "יחד", "לבם", "ומבין", "אל", "כל", "מעשיהם:"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 25).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((paragraph13.drop 28).take 2 = ["בית", "דוד"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((paragraph14.drop 1).take 1 = ["רבב\"ח"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((paragraph14.drop 9).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (a b c : Nat) :
    (participant «king-david» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 2 = ["כבני", "אמרנא"] ∧
     (words.drop 18).take 3 = ["כמעלות", "בית", "מרון"] ∧
     (words.drop 26).take 4 = ["כחיילות", "של", "בית", "דוד"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g n : Nat) :
    (participant «king-david» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 4 = ["וכולן", "נסקרין", "בסקירה", "אחת"]) ∧
    (g = 1 → 0 < n → g ≤ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LikeSheepExplanations
