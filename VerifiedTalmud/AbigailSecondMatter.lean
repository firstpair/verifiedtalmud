import VerifiedTalmud.Catalog
/-! 14b:1–2. The reply is that Saul still reigns and the claimant’s coinage is not yet current. The flag marks recognized kingship. The inference is that naming one matter points to at least one other, identified as the episode of Bathsheba. -/
namespace Talmud.AbigailSecondMatter
open Catalog

def paragraph1 : List String := ["מורד", "במלכות", "הוא", "ולא", "צריך", "למידייניה", "אמרה", "לו", "עדיין", "שאול", "קיים", "ולא", "יצא", "טבעך", "בעולם", "אמר", "לה", "(שמואל", "א", "כה,", "לג)", "ברוך", "טעמך", "וברוכה", "את", "אשר", "כליתני", "[היום", "הזה]", "מבא", "בדמים"]
def paragraph2 : List String := ["דמים", "תרתי", "משמע", "אלא", "מלמד", "שגילתה", "את", "שוקה", "והלך", "לאורה", "ג'", "פרסאות", "אמר", "לה", "השמיעי", "לי", "אמרה", "לו", "(שמואל", "א", "כה,", "לא)", "לא", "תהיה", "זאת", "לך", "לפוקה", "זאת", "מכלל", "דאיכא", "אחריתי", "ומאי", "ניהו", "מעשה", "דבת", "שבע", "ומסקנא", "הכי", "הואי"]

def words : List String := paragraph1 ++ paragraph2
abbrev rebelAgainst (kingRecognized : Bool) := kingRecognized

def inPassage (p : Person) : Bool :=
  if p = «king-saul» then decide ((words.drop 9).take 1 = ["שאול"]) else
  if p = «batsheva3» then decide ((words.drop 65).take 2 = ["דבת", "שבע"]) else
  false

theorem textualCase  :
    (inPassage «king-saul» = true ∧
     inPassage «batsheva3» = true ∧
     (words.drop 8).take 7 = ["עדיין", "שאול", "קיים", "ולא", "יצא", "טבעך", "בעולם"]) ∧
    (rebelAgainst false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t o : Nat) :
    (inPassage «king-saul» = true ∧
     inPassage «batsheva3» = true ∧
     (words.drop 58).take 4 = ["זאת", "מכלל", "דאיכא", "אחריתי"]) ∧
    (t = 1 → 1 ≤ o → 2 ≤ t + o) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AbigailSecondMatter
