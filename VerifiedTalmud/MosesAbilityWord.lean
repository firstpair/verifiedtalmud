import VerifiedTalmud.Catalog
/-! 32a:27. The next paragraph identifies Moses as the speaker. The cited expression uses the abstract noun for ability. The proposed masculine form lacks the final letter tav. The distinction concerns spelling in the two readings. -/
namespace Talmud.MosesAbilityWord
open Catalog

def words : List String := ["(במדבר", "יד,", "טז)", "מבלתי", "יכולת", "ה'", "יכול", "ה'", "מיבעי", "ליה"]

def context32ap28 : List String := ["אמר", "רבי", "אלעזר", "אמר", "משה", "לפני", "הקב\"ה", "רבש\"ע", "עכשיו", "יאמרו", "אומות", "העולם", "תשש", "כחו", "כנקבה", "ואינו", "יכול", "להציל", "אמר", "הקב\"ה", "למשה", "והלא", "כבר", "ראו", "נסים", "וגבורות", "שעשיתי", "להם", "על", "הים", "אמר", "לפניו", "רבונו", "של", "עולם", "עדיין", "יש", "להם", "לומר", "למלך", "אחד", "יכול", "לעמוד", "לשלשים", "ואחד", "מלכים", "אינו", "יכול", "לעמוד"]
def form (cited : Bool) := if cited then "יכולת" else "יכול"
def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context32ap28.drop 3).take 2 = ["אמר", "משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 3).take 3 = ["מבלתי", "יכולת", "ה'"]) ∧
    (form true = "יכולת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (cited : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 6).take 4 = ["יכול", "ה'", "מיבעי", "ליה"]) ∧
    ((form cited).length = 5 ↔ cited = true) := by
  refine ⟨by decide, ?_⟩
  cases cited <;> decide

end Talmud.MosesAbilityWord
