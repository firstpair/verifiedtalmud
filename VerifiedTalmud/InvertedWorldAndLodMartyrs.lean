import VerifiedTalmud.Catalog
/-! 10b:5–6. The flags record high standing here and there. His father, Rabbi Yehoshua, is told that scholars stand there as they stand here. Rabbi Akiva and his colleagues had more to their credit than martyrdom. The saying is therefore referred to the slain of Lod, which is a place. -/
namespace Talmud.InvertedWorldAndLodMartyrs
open Catalog

def paragraph5 : List String := ["וא\"ר", "אבהו", "שאלו", "את", "שלמה", "איזהו", "בן", "העולם", "הבא", "אמר", "להם", "כל", "(ישעיהו", "כד,", "כג)", "שכנגד", "זקניו", "כבוד", "כי", "הא", "דיוסף", "בריה", "דר'", "יהושע", "חלש", "אינגיד", "א\"ל", "אבוה", "מאי", "חזית", "אמר", "ליה", "עולם", "הפוך", "ראיתי", "עליונים", "למטה", "ותחתונים", "למעלה", "אמר", "ליה", "עולם", "ברור", "ראית", "ואנן", "היכי", "חזיתינן", "[א\"ל]", "כי", "היכי", "דחשבינן", "הכא", "חשבינן", "התם"]
def paragraph6 : List String := ["ושמעתי", "שהיו", "אומרים", "אשרי", "מי", "שבא", "לכאן", "ותלמודו", "בידו", "ושמעתי", "שהיו", "אומרים", "הרוגי", "מלכות", "אין", "כל", "בריה", "יכולה", "לעמוד", "במחיצתן", "מאן", "נינהו", "אילימא", "ר\"ע", "וחבריו", "משום", "הרוגי", "מלכות", "ותו", "לא", "פשיטא", "בלאו", "הכי", "נמי", "אלא", "הרוגי", "לוד"]

def words : List String := paragraph5 ++ paragraph6
abbrev inverted (highHere highThere : Bool) := highHere != highThere
abbrev singled (slainByCrown otherMerit : Bool) := slainByCrown && !otherMerit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["אבהו", "שאלו"]) else
  if p = «king-solomon» then decide ((words.drop 3).take 2 = ["את", "שלמה"]) else
  if p = «rav-yosef-b-r-yehoshua» then decide ((words.drop 20).take 4 = ["דיוסף", "בריה", "דר'", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 77).take 2 = ["ר\"ע", "וחבריו"]) else
  false

theorem textualCase (h t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rav-yosef-b-r-yehoshua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 7 = ["עולם", "הפוך", "ראיתי", "עליונים", "למטה", "ותחתונים", "למעלה"] ∧
     (words.drop 48).take 6 = ["כי", "היכי", "דחשבינן", "הכא", "חשבינן", "התם"]) ∧
    (inverted h t = false ↔ h = t) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

theorem consequence (k o : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rav-yosef-b-r-yehoshua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 66).take 8 = ["הרוגי", "מלכות", "אין", "כל", "בריה", "יכולה", "לעמוד", "במחיצתן"] ∧
     (words.drop 79).take 5 = ["משום", "הרוגי", "מלכות", "ותו", "לא"]) ∧
    (singled k o = true ↔ k = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

end Talmud.InvertedWorldAndLodMartyrs
