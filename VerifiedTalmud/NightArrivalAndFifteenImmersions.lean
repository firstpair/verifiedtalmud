import VerifiedTalmud.Catalog
/-! 69b:3–5. Use eight for ziva at either arrival and the minimum seven for menstruation in the general statement. The night case adds one to the total. The proposed inference assumes no earlier count. Rav Aḥa son of Rav Yosef replies to Rav Ashi in 69b:6 that the woman may report counting without remembering how much. Test the specific inference to a compulsory restart under that alternative. -/
namespace Talmud.NightArrivalAndFifteenImmersions
open Catalog

def paragraph3 : List String := ["בלילותא", "תמני", "לנדה", "בעי"]
def paragraph4 : List String := ["זיבה", "דפסיקא", "ליה", "דלא", "שנא", "כי", "אתיא", "קמן", "ביממא", "לא", "שנא", "כי", "אתיא", "קמן", "בליליא", "חשיב", "לה", "נדה", "דלא", "פסיקא", "ליה", "דכי", "אתיא", "קמן", "בלילותא", "בעי", "תמני", "ביממא", "לא", "קבעי", "תמני", "לא", "קחשיב", "לה"]
def paragraph5 : List String := ["ואי", "ס\"ד", "ספורין", "לפנינו", "בעינן", "כל", "הני", "טבילות", "למה", "לי", "תספור", "ז'", "והדר", "תטבול", "אלא", "לאו", "שמע", "מינה", "רבנן", "היא", "דאמרי", "לא", "בעינן", "ספורין", "לפנינו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def context69bp6 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "יוסף", "לרב", "אשי", "לאו", "תרוצי", "קמתרצינן", "לה", "תריץ", "ואימא", "הכי", "ספרתי", "ואיני", "יודעת", "כמה", "ספרתי", "אם", "בימי", "נדה", "ספרתי", "ואם", "בימי", "זיבה", "ספרתי", "מטבילין", "אותה", "ט\"ו", "טבילות"]
def niddah (night : Bool) : Nat := if night then 8 else 7
def count (night : Bool) := niddah night + 8
def requiresRestart (witnessedOnly alreadyCounted : Bool) := witnessedOnly && !alreadyCounted
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yosef» then decide ((context69bp6.drop 2).take 5 = ["רב", "אחא", "בריה", "דרב", "יוסף"]) else
  if p = «rav-ashi» then decide ((context69bp6.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (night : Bool) :
    ((words.drop 0).take 4 = ["בלילותא", "תמני", "לנדה", "בעי"] ∧
     (words.drop 4).take 3 = ["זיבה", "דפסיקא", "ליה"] ∧
     (words.drop 21).take 4 = ["נדה", "דלא", "פסיקא", "ליה"] ∧
     (words.drop 31).take 7 = ["ביממא", "לא", "קבעי", "תמני", "לא", "קחשיב", "לה"]) ∧
    ((count night = 15 ↔ night = false) ∧ 15 ≤ count night ∧ count night ≤ 16) := by
  refine ⟨by decide, ?_⟩
  cases night <;> decide

theorem consequence (strict : Bool) :
    (inPassage «rav-aha-b-yosef» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 40).take 3 = ["ספורין", "לפנינו", "בעינן"] ∧
     (words.drop 48).take 4 = ["תספור", "ז'", "והדר", "תטבול"] ∧
     (words.drop 59).take 4 = ["לא", "בעינן", "ספורין", "לפנינו"]) ∧
    (((context69bp6.drop 16).take 5 = ["ספרתי", "ואיני", "יודעת", "כמה", "ספרתי"]) ∧ (requiresRestart strict false ≠ requiresRestart strict true ↔ strict = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

end Talmud.NightArrivalAndFifteenImmersions
