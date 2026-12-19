import VerifiedTalmud.Catalog
/-! 104a:19. For the firstborn later found unfit, model the closing decision of the Sages. The disagreement in the preceding report about Rabbi Akiva concerns the hide alone. The Sages require burning. The competing permission reported by Rabbi Ḥiyya bar Abba in Rabbi Yoḥanan’s name is restricted to prior expert authorization. -/
namespace Talmud.FirstbornBurialAndHide
open Catalog

def words : List String := ["והלכתא", "כדברי", "חכמים", "(בשר", "בקבורה", "והעור", "בשריפה):"]

def context104ap16 : List String := ["קסבר", "נמצאת", "טריפה", "בבני", "מעיים", "מרצה", "דיקא", "נמי", "דקתני", "א\"ר", "עקיבא", "מדבריו", "למדנו", "שהמפשיט", "את", "הבכור", "ונמצא", "טריפה", "שיאותו", "הכהנים", "בעורו", "ש\"מ"]
def context104ap18 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הלכה", "כר\"ע", "ואף", "ר\"ע", "לא", "אמר", "אלא", "כשהתירו", "מומחה", "אבל", "לא", "התירו", "מומחה", "לא"]
inductive Part where
  | meat | hide
  deriving DecidableEq
inductive Outcome where
  | burial | burning | use
  deriving DecidableEq
def disposition (akiva authorized : Bool) : Part → Outcome
  | .meat => .burial
  | .hide => if akiva && authorized then .use else .burning
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context104ap16.drop 10).take 2 = ["עקיבא", "מדבריו"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context104ap18.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context104ap18.drop 5).take 2 = ["יוחנן", "הלכה"]) else
  false

theorem textualCase (approval : Bool) (x : Part) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["והלכתא", "כדברי", "חכמים"] ∧
     (words.drop 3).take 2 = ["(בשר", "בקבורה"]) ∧
    (disposition false approval x = .burial ↔ x = .meat) := by
  refine ⟨by decide, ?_⟩
  cases approval <;> cases x <;> decide

theorem consequence (authorization : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 2 = ["והעור", "בשריפה):"]) ∧
    (disposition false authorization .hide = .burning ∧ (disposition true authorization .hide = .use ↔ authorization = true)) := by
  refine ⟨by decide, ?_⟩
  cases authorization <;> decide

end Talmud.FirstbornBurialAndHide
