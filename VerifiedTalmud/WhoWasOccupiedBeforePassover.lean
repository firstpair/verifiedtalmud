import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.SeventhEve
/-! 25a:11. Rabbi Yosei HaGelili identifies the bearers of Joseph’s coffin. Condition on an early enough ending date as in the later objection. Count the starting day as day one. Compare Joseph’s bearers with Rabbi Akiva’s Mishael and Elzaphan attending to Nadav and Avihu. Apply Rabbi Yitzḥak’s timing test as formalized in SeventhEve. The candidate predicate labels the proposal being tested. On day fourteen it selects only day eight as a possible start. -/
namespace Talmud.WhoWasOccupiedBeforePassover
open Catalog

def words : List String := ["והעוסק", "במצוה", "פטור", "מן", "המצוה", "מהכא", "נפקא", "מהתם", "נפקא", "דתניא", "(במדבר", "ט,", "ו)", "ויהי", "אנשים", "אשר", "היו", "טמאים", "לנפש", "אדם", "וגו'", "אותם", "אנשים", "מי", "היו", "נושאי", "ארונו", "של", "יוסף", "היו", "דברי", "ר'", "יוסי", "הגלילי"]
def context25bp1 : List String := ["ר\"ע", "אומר", "מישאל", "ואלצפן", "היו", "שהיו", "עוסקין", "בנדב", "ואביהוא", "ר'", "יצחק", "אומר", "אם", "נושאי", "ארונו", "של", "יוסף", "היו", "כבר", "היו", "יכולין", "ליטהר", "אם", "מישאל", "ואלצפן", "היו", "יכולין", "היו", "ליטהר"]
def context25bp2 : List String := ["אלא", "עוסקין", "במת", "מצוה", "היו", "שחל", "שביעי", "שלהן", "להיות", "בערב", "פסח", "שנאמר", "(במדבר", "ט,", "ו)", "ולא", "יכלו", "לעשות", "הפסח", "ביום", "ההוא", "ביום", "ההוא", "אין", "יכולין", "לעשות", "הא", "למחר", "יכולין", "לעשות"]


open SeventhEve

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 32).take 2 = ["יוסי", "הגלילי"]) else
  if p = «joseph» then decide ((words.drop 27).take 2 = ["של", "יוסף"]) else
  if p = «rabbi-akiva» then decide ((context25bp1.drop 0).take 2 = ["ר\"ע", "אומר"]) else
  if p = «mishael-of-uzziel» then decide ((context25bp1.drop 2).take 1 = ["מישאל"]) else
  if p = «elzaphan-of-uzziel» then decide ((context25bp1.drop 3).take 1 = ["ואלצפן"]) else
  if p = «yitzhak-on-the-seventh-day» then decide ((context25bp1.drop 9).take 2 = ["ר'", "יצחק"]) else
  if p = «nadav» then decide ((context25bp1.drop 7).take 1 = ["בנדב"]) else
  if p = «abihu» then decide ((context25bp1.drop 8).take 1 = ["ואביהוא"]) else
  false

theorem earlierService (last eve : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 21).take 9 = ["אותם", "אנשים", "מי", "היו", "נושאי", "ארונו", "של", "יוסף", "היו"]) ∧
    (last + 7 ≤ eve → last + 6 < eve ∧ last + 6 ≠ eve) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoProposals (s : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «mishael-of-uzziel» = true ∧
     inPassage «elzaphan-of-uzziel» = true ∧
     inPassage «yitzhak-on-the-seventh-day» = true ∧
     inPassage «nadav» = true ∧
     inPassage «abihu» = true ∧
     (context25bp2.drop 5).take 6 = ["שחל", "שביעי", "שלהן", "להיות", "בערב", "פסח"] ∧
     (words.drop 0).take 7 = ["והעוסק", "במצוה", "פטור", "מן", "המצוה", "מהכא", "נפקא"] ∧
     (words.drop 21).take 4 = ["אותם", "אנשים", "מי", "היו"]) ∧
    (candidate «rabbi-akiva» s 14 ↔ s = 8) := by
  refine ⟨by decide, ?_⟩
  simp [candidate] <;> omega

end Talmud.WhoWasOccupiedBeforePassover
