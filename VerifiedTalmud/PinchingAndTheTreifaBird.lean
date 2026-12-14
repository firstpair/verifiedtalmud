import VerifiedTalmud.Catalog
/-! 69b:2–4. The flags mark slaughter, pinching, and the rule that an a fortiori inference goes no further than its source (dayo). Without that limit, pinching, which makes the bird fit to eat, also purifies a treifa from carcass impurity. It is enough for the bird to be like the animal carcass it is learned from: slaughter purifies it, pinching does not. Rabbi Yosei is the Tanna. -/
namespace Talmud.PinchingAndTheTreifaBird
open Catalog

def paragraph2 : List String := ["א\"ר", "מאיר", "ק\"ו", "אם", "נבלת", "בהמה", "שמטמאה", "במגע", "ובמשא", "שחיטתה", "מטהרת", "טריפתה", "מטומאתה", "נבלת", "העוף", "שאינו", "מטמא", "במגע", "ובמשא", "אינו", "דין", "שתהא", "שחיטתו", "מטהרת", "טריפתו", "מטומאתו"]
def paragraph3 : List String := ["מה", "מצינו", "בשחיטתו", "שהיא", "מכשרתה", "לאכילה", "ומטהרת", "טריפתו", "מטומאתו", "אף", "מליקתו", "שהיא", "מכשרתו", "באכילה", "תטהר", "טריפתו", "מידי", "טומאתו"]
def paragraph4 : List String := ["רבי", "יוסי", "אומר", "דיה", "כנבלת", "בהמה", "שחיטתה", "מטהרתה", "ולא", "מליקתה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev purifies (slaughter pinching dayo : Bool) : Bool := slaughter || (pinching && !dayo)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["א\"ר", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 44).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (p d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 9 = ["אף", "מליקתו", "שהיא", "מכשרתו", "באכילה", "תטהר", "טריפתו", "מידי", "טומאתו"]) ∧
    (purifies false true false = true ∧ purifies true p d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 47).take 6 = ["דיה", "כנבלת", "בהמה", "שחיטתה", "מטהרתה", "ולא"]) ∧
    (purifies false true true = false ∧ purifies s p false = (s || p)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.PinchingAndTheTreifaBird
