import VerifiedTalmud.Catalog
/-! 40a:8–9. Use 0 is food, 1 laundering, 2 a poultice; the flag marks Rabbi Yosei’s view. He permits laundering from “for you”, all your needs; the first Tanna forbids it. The flag is as before. Even for him, a poultice is excluded. -/
namespace Talmud.ForFoodButNotForPoultice
open Catalog

def paragraph8 : List String := ["מ\"ט", "דת\"ק", "דאמר", "קרא", "לאכלה", "ולא", "למשרה", "ולא", "לכבוסה", "מ\"ט", "דרבי", "יוסי", "אמר", "קרא", "לכם", "לכם", "לכל", "צרכיכם", "ואפילו", "למשרה", "ולכבוסה", "ות\"ק", "הא", "כתיב", "לכם", "ההוא", "לכם", "דומיא", "דלאכלה", "מי", "שהנאתו", "וביעורו", "שוה", "יצאו", "משרה", "וכבוסה", "שהנאתן", "אחר", "ביעורן"]
def paragraph9 : List String := ["ורבי", "יוסי", "הא", "כתיב", "לאכלה", "ההוא", "מיבעי", "ליה", "לאכלה", "ולא", "למלוגמא", "כדתניא", "לאכלה", "ולא", "למלוגמא", "אתה", "אומר", "לאכלה", "ולא", "למלוגמ'", "או", "אינו", "אלא", "ולא", "לכבוסה", "כשהוא", "אומר", "לכם", "הרי", "לכבוסה", "אמור", "הא", "מה", "אני", "מקיים", "לאכלה", "לאכלה", "ולא", "למלוגמא", "מה", "ראית", "לרבות", "את", "הכבוסה", "ולהוציא", "את", "המלוגמא"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitsLaundering (yose : Bool) : Bool := yose
abbrev permittedUse (yose : Bool) (use : Nat) : Bool := use = 0 || (use = 1 && yose)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 2 = ["דרבי", "יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 6 = ["לכם", "לכל", "צרכיכם", "ואפילו", "למשרה", "ולכבוסה"]) ∧
    (permittedUse y 1 = y ∧ permittedUse y 0 = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 47).take 3 = ["לאכלה", "ולא", "למלוגמא"]) ∧
    (permittedUse y 2 = false ∧ permitsLaundering y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ForFoodButNotForPoultice
