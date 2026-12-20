import VerifiedTalmud.Catalog
/-! 18a:6. Rav Ashi cites Abraham to explain continued responsibility for burial. Treat proximity as the cemetery restriction and responsibility or guarding as separate exemptions. The input says whether one is within the zone, leaving exact equality unspecified. For two nonrelatives beyond the proximity restriction, one relieves the other. Model Ben Azzai’s boat exception by permitting both to leave the watch together only under that allowance. The boat example itself concerns prayer. -/
namespace Talmud.FourCubitsAndTheWatch
open Catalog

def words : List String := ["מתו", "ומשמרו", "אין", "אבל", "מהלך", "בבית", "הקברות", "לא", "והתניא", "לא", "יהלך", "אדם", "בבית", "הקברות", "ותפילין", "בראשו", "וספר", "תורה", "בזרועו", "וקורא", "ואם", "עושה", "כן", "עובר", "משום", "(משלי", "יז,", "ה)", "לועג", "לרש", "חרף", "עושהו"]
def context18ap3 : List String := ["קתני", "מיהת", "פטור", "מקריאת", "שמע", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה", "אמר", "רב", "פפא", "תרגמא", "אמחזיר", "פניו", "ואוכל", "רב", "אשי", "אמר", "כיון", "שמוטל", "עליו", "לקוברו", "כמוטל", "לפניו", "דמי", "שנאמר", "(בראשית", "כג,", "ג)", "ויקם", "אברהם", "מעל", "פני", "מתו", "ונאמר", "ואקברה", "מתי", "מלפני", "כל", "זמן", "שמוטל", "עליו", "לקוברו", "כמוטל", "לפניו", "דמי"]
def context18ap8 : List String := ["גופא", "המשמר", "את", "המת", "אע\"פ", "שאינו", "מתו", "פטור", "מקריאת", "שמע", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה", "היו", "שנים", "זה", "משמר", "וזה", "קורא", "וזה", "משמר", "וזה", "קורא", "בן", "עזאי", "אומר", "היו", "באים", "בספינה", "מניחו", "בזוית", "זו", "ומתפללין", "שניהם", "בזוית", "אחרת"]
def context18ap5 : List String := ["והתניא", "המשמר", "את", "המת", "אע\"פ", "שאינו", "מתו", "פטור", "מק\"ש", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה", "משמרו", "אע\"פ", "שאינו", "מתו", "מתו", "אע\"פ", "שאינו", "משמרו"]
def context18ap7 : List String := ["התם", "תוך", "ארבע", "[אמות]", "הוא", "דאסור", "חוץ", "לארבע", "אמות", "חייב", "דאמר", "מר", "מת", "תופס", "ד'", "אמות", "לק\"ש", "הכא", "חוץ", "לד'", "אמות", "נמי", "פטור:"]


def freeToRead (responsible watches nearby : Bool) := !(responsible || watches || nearby)
def canLeave (boat permit : Bool) := boat && permit

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((context18ap3.drop 35).take 1 = ["אברהם"]) else
  if p = «rav-ashi» then decide ((context18ap3.drop 20).take 2 = ["רב", "אשי"]) else
  if p = «shimon-b-azzai» then decide ((context18ap8.drop 28).take 2 = ["בן", "עזאי"]) else
  false

theorem outside (burial watch : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «rav-ashi» = true ∧
     (context18ap5.drop 17).take 8 = ["משמרו", "אע\"פ", "שאינו", "מתו", "מתו", "אע\"פ", "שאינו", "משמרו"] ∧
     (context18ap7.drop 6).take 4 = ["חוץ", "לארבע", "אמות", "חייב"] ∧
     (words.drop 0).take 8 = ["מתו", "ומשמרו", "אין", "אבל", "מהלך", "בבית", "הקברות", "לא"]) ∧
    ((freeToRead burial watch false ≠ freeToRead burial watch true ↔ burial = false ∧ watch = false) ∧ (freeToRead burial watch false = false ↔ burial = true ∨ watch = true)) := by
  refine ⟨by decide, ?_⟩
  cases burial <;> cases watch <;> decide

theorem relief (first boat permit : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (context18ap8.drop 18).take 6 = ["היו", "שנים", "זה", "משמר", "וזה", "קורא"] ∧
     (context18ap7.drop 6).take 4 = ["חוץ", "לארבע", "אמות", "חייב"] ∧
     (words.drop 9).take 7 = ["לא", "יהלך", "אדם", "בבית", "הקברות", "ותפילין", "בראשו"]) ∧
    ((freeToRead false first false ≠ freeToRead false (!first) false) ∧ ((freeToRead false (!(canLeave boat permit)) false = true) ↔ boat = true ∧ permit = true)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases boat <;> cases permit <;> decide

end Talmud.FourCubitsAndTheWatch
