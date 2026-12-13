import VerifiedTalmud.Catalog
/-! 7a:9. In Shmuel’s comparison of the proverb with Amos, a run still within three whose next offense lies beyond three has length exactly three. This formalizes the count alone. For either count in the proverb, the smallest further number needed to reach the fourth is precisely four minus the starting count. -/
namespace Talmud.ThirdAndFourthTransgressions
open Catalog

def words : List String := ["ההוא", "דהוה", "קאמר", "ואזיל", "אתרתי", "תלת", "גנבא", "לא", "מיקטל", "א\"ל", "שמואל", "לרב", "יהודה", "קרא", "כתיב", "(עמוס", "ב,", "ו)", "כה", "אמר", "ה'", "על", "שלשה", "פשעי", "ישראל", "ועל", "ארבעה", "לא", "אשיבנו"]

def beyond (limit n : Nat) := limit < n

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 5 = ["אתרתי", "תלת", "גנבא", "לא", "מיקטל"] ∧
     (words.drop 21).take 8 = ["על", "שלשה", "פשעי", "ישראל", "ועל", "ארבעה", "לא", "אשיבנו"]) ∧
    ((¬beyond 3 n ∧ beyond 3 (n+1)) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold beyond
  omega

theorem consequence (n k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 6 = ["א\"ל", "שמואל", "לרב", "יהודה", "קרא", "כתיב"] ∧
     (words.drop 21).take 8 = ["על", "שלשה", "פשעי", "ישראל", "ועל", "ארבעה", "לא", "אשיבנו"]) ∧
    ((n = 2 ∨ n = 3) → (beyond 3 (n+k) ↔ 4-n ≤ k)) := by
  refine ⟨by decide, ?_⟩
  unfold beyond
  omega

end Talmud.ThirdAndFourthTransgressions
