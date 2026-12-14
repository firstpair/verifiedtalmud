import VerifiedTalmud.Catalog
/-! 53a:10–12. Lesson 0 is that matza is indispensable, lesson 1 that the dough is kneaded with lukewarm water and guarded. The flag says the verse uses the longer word “it shall be” (tihye) rather than “it is”. Rabbi Ami reads tihye as haḥaye, preserve it, answering Rabbi Perida’s question. The Gemara answers that the verse could have written “it is matza”; writing “it shall be” yields two lessons, indispensability and lukewarm kneading. -/
namespace Talmud.LukewarmKneadingFromItShallBe
open Catalog

def paragraph10 : List String := ["בעא", "מינה", "ר'", "פרידא", "מר'", "אמי", "מנין", "לכל", "המנחות", "שנילושות", "בפושרין", "ומשמרן", "שלא", "יחמיצו", "נלמדנה", "מפסח", "דכתיב", "(שמות", "יב,", "יז)", "ושמרתם", "את", "המצות"]
def paragraph11 : List String := ["אמר", "ליה", "בגופה", "כתיב", "(ויקרא", "ב,", "ה)", "מצה", "תהיה", "החייה"]
def paragraph12 : List String := ["והא", "אפיקתיה", "לעכב", "אם", "כן", "ליכתוב", "קרא", "מצה", "היא", "מאי", "תהיה", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev lessons (extraWord : Bool) : Nat := if extraWord then 2 else 1
abbrev derived (lesson : Nat) (extraWord : Bool) : Bool := decide (lesson < lessons extraWord)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-perida» then decide ((words.drop 2).take 4 = ["ר'", "פרידא", "מר'", "אמי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 4).take 2 = ["מר'", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 30).take 3 = ["מצה", "תהיה", "החייה"]) ∧
    (derived 1 true = true ∧ derived 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 44).take 3 = ["שמעת", "מינה", "תרתי"]) ∧
    (lessons true = 2 ∧ derived 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LukewarmKneadingFromItShallBe
