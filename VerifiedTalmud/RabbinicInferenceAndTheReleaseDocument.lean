import VerifiedTalmud.Catalog
/-! 42b:13–14. In the proposed compromise follow Rabbi Tarfon for tooth and eye and Rabbi Akiva for other limbs. The latter rule is derived by exposition. Calling it a penalty would misclassify its basis. Test the ownership route to teruma alone. In Rav Mesharshiyya’s example Elijah could identify a child who is actually owned. The unresolved test concerns someone lacking only the release document. -/
namespace Talmud.RabbinicInferenceAndTheReleaseDocument
open Catalog

def paragraph13 : List String := ["קנס", "הא", "קראי", "קא", "דרשינן", "אלא", "אימא", "הואיל", "ומדרש", "חכמים", "הוא"]
def paragraph14 : List String := ["איבעיא", "להו", "מעוכב", "גט", "שחרור", "אוכל", "בתרומה", "או", "אינו", "אוכל", "(ויקרא", "כב,", "יא)", "קנין", "כספו", "אמר", "רחמנא", "והאי", "לאו", "קנין", "כספו", "הוא", "או", "דלמא", "כיון", "דמחוסר", "גט", "שחרור", "קנין", "כספו", "קרינא", "ביה"]

def words : List String := paragraph13 ++ paragraph14
def context42bp12 : List String := ["המכריעין", "לפני", "חכמים", "אומרים", "נראים", "דברי", "ר'", "טרפון", "בשן", "ועין", "הואיל", "ותורה", "זכתה", "לו", "ודברי", "ר\"ע", "בשאר", "אברים", "הואיל", "וקנס", "חכמים", "הוא"]
def context42bp15 : List String := ["ת\"ש", "דאמר", "רב", "משרשיא", "כהנת", "שנתערב", "ולדה", "בולד", "שפחתה", "הרי", "אלו", "אוכלין", "בתרומה", "וחולקין", "חלק", "אחד", "על", "הגורן", "הגדילו", "התערובות", "משחררין", "זה", "את", "זה"]
def context42bp16 : List String := ["הכי", "השתא", "התם", "אם", "יבא", "אליהו", "ויאמר", "בחד", "מינייהו", "דעבד", "הוא", "קנין", "כספו", "קרינא", "ביה", "הכא", "לאו", "קנין", "כספו", "הוא", "כלל"]
inductive Basis where
  | explicitVerse | exposition | penalty
  deriving DecidableEq
def sourceOf (toothOrEye : Bool) := if toothOrEye then Basis.explicitVerse else .exposition
def mayEat (owned waiting documentEnough : Bool) := owned || (waiting && documentEnough)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((context42bp12.drop 6).take 4 = ["ר'", "טרפון", "בשן", "ועין"]) else
  if p = «rabbi-akiva» then decide ((context42bp12.drop 14).take 4 = ["ודברי", "ר\"ע", "בשאר", "אברים"]) else
  if p = «rav-mesharshiya» then decide ((context42bp15.drop 1).take 3 = ["דאמר", "רב", "משרשיא"]) else
  if p = «elijah» then decide ((context42bp16.drop 3).take 3 = ["אם", "יבא", "אליהו"]) else
  false

theorem textualCase (explicitCase : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["קנס", "הא", "קראי", "קא", "דרשינן"] ∧
     (words.drop 7).take 4 = ["הואיל", "ומדרש", "חכמים", "הוא"]) ∧
    (((context42bp12.drop 18).take 4 = ["הואיל", "וקנס", "חכמים", "הוא"]) ∧ (sourceOf explicitCase ≠ .penalty ∧ (sourceOf explicitCase = .exposition ↔ explicitCase = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases explicitCase <;> decide

theorem consequence (owned waiting : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 13).take 8 = ["מעוכב", "גט", "שחרור", "אוכל", "בתרומה", "או", "אינו", "אוכל"] ∧
     (words.drop 28).take 5 = ["והאי", "לאו", "קנין", "כספו", "הוא"] ∧
     (words.drop 35).take 8 = ["כיון", "דמחוסר", "גט", "שחרור", "קנין", "כספו", "קרינא", "ביה"]) ∧
    (((context42bp15.drop 5).take 8 = ["שנתערב", "ולדה", "בולד", "שפחתה", "הרי", "אלו", "אוכלין", "בתרומה"] ∧ (context42bp16.drop 9).take 6 = ["דעבד", "הוא", "קנין", "כספו", "קרינא", "ביה"]) ∧ (mayEat owned waiting true ≠ mayEat owned waiting false ↔ owned = false ∧ waiting = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases owned <;> cases waiting <;> decide

end Talmud.RabbinicInferenceAndTheReleaseDocument
