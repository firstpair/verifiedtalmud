import VerifiedTalmud.Catalog
/-! 5a:5–6. Both are forbidden; with “I am vowed from you” only the speaker. The flags mark each wording; the result is whether the friend is forbidden. With “I am vowed from you” both are forbidden, unless he said “that I eat from you.” The first flag marks the wording, the second the added phrase. -/
namespace Talmud.ModarAniLachAndModarniHeimach
open Catalog

def paragraph5 : List String := ["אלא", "הכי", "אתמר", "דר'", "יוסי", "בר'", "חנינא", "מודר", "אני", "לך", "שניהם", "אסורין", "מודרני", "הימך", "הוא", "אסור", "וחברו", "מותר"]
def paragraph6 : List String := ["והא", "מתניתין", "דקתני", "הימך", "ואוקימנא", "למתניתין", "לשמואל", "בכולן", "עד", "שיאמר", "שאני", "טועם", "לך", "ושאני", "אוכל", "לך", "הוא", "דאסור", "וחברו", "מותר", "אבל", "במודרני", "הימך", "שניהם", "אסורין"]

def words : List String := paragraph5 ++ paragraph6
abbrev friendForbidden (modarAniLach modarniHeimach : Bool) := modarAniLach && !modarniHeimach
abbrev shmuelBoth (modarniHeimach saidIEatFromYou : Bool) := modarniHeimach && !saidIEatFromYou

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 2 = ["למתניתין", "לשמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["מודר", "אני", "לך", "שניהם", "אסורין"]) ∧
    (friendForbidden true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 5 = ["אבל", "במודרני", "הימך", "שניהם", "אסורין"]) ∧
    (shmuelBoth true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ModarAniLachAndModarniHeimach
