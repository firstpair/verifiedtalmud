import VerifiedTalmud.Catalog
/-! 24b:1. In the conversation of Rabban Gamliel, Rabbi Elazar ben Azarya, Rabbi Yehoshua and Rabbi Akiva, the others contrast the security of Rome with the burned sanctuary. Test the two premises of their question. Assume his ordering of the benefits due to the two groups. Any lower bound suggested by the observed benefit to transgressors then also bounds the benefit to those who do God’s will. -/
namespace Talmud.AkivasDifferentResponse
open Catalog

def words : List String := ["באש", "ולא", "נבכה", "אמר", "להן", "לכך", "אני", "מצחק", "ומה", "לעוברי", "רצונו", "כך", "לעושי", "רצונו", "על", "אחת", "כמה", "וכמה"]

def context24ap33 : List String := ["וכבר", "היה", "ר\"ג", "ורבי", "אלעזר", "בן", "עזריה", "ורבי", "יהושע", "ורבי", "עקיבא", "מהלכין", "בדרך", "ושמעו", "קול", "המונה", "של", "רומי", "מפלטה", "[ברחוק]", "מאה", "ועשרים", "מיל", "והתחילו", "בוכין", "ורבי", "עקיבא", "משחק", "אמרו", "לו", "מפני", "מה", "אתה", "משחק", "אמר", "להם", "ואתם", "מפני", "מה", "אתם", "בוכים", "אמרו", "לו", "הללו", "כושיים", "שמשתחוים", "לעצבים", "ומקטרים", "לעבודת", "כוכבים", "יושבין", "בטח", "והשקט", "ואנו", "בית", "הדום", "רגלי", "אלהינו", "שרוף"]
def observedContrast (quiet burned : Bool) := quiet && burned
def lowerBound (wrong right reward : Nat) := wrong ≤ right ∧ reward ≤ wrong
def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((context24ap33.drop 1).take 2 = ["היה", "ר\"ג"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((context24ap33.drop 3).take 4 = ["ורבי", "אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context24ap33.drop 7).take 2 = ["ורבי", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((context24ap33.drop 25).take 3 = ["ורבי", "עקיבא", "משחק"]) else
  false

theorem textualCase (secure destroyed : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["באש", "ולא", "נבכה"]) ∧
    (observedContrast secure destroyed = true ↔ secure = true ∧ destroyed = true) := by
  refine ⟨by decide, ?_⟩
  cases secure <;> cases destroyed <;> decide

theorem consequence (w r b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 10 = ["ומה", "לעוברי", "רצונו", "כך", "לעושי", "רצונו", "על", "אחת", "כמה", "וכמה"]) ∧
    (lowerBound w r b → b ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold lowerBound
  omega

end Talmud.AkivasDifferentResponse
