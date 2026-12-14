import VerifiedTalmud.Catalog
/-! 20b:3–4. The flags record whether the mound is in a city next to a cemetery and whether it is on the path to a cemetery. An ordinary city or path raises no presumption, since Reish Lakish says the land of Israel was declared pure on a pretext. The flags record whether the mound is on the cemetery path and whether the burial fell at twilight before the Sabbath. Then the dead are sometimes buried in a mound on the way. -/
namespace Talmud.MoundNearTheCemetery
open Catalog

def paragraph3 : List String := ["מאי", "עיר", "ומאי", "דרך", "אילימא", "עיר", "עיר", "ממש", "דרך", "דרך", "ממש", "מספיקא", "מי", "מחזקינן", "טומאה", "והאמר", "ריש", "לקיש", "עילה", "מצאו", "וטהרו", "ארץ", "ישראל", "א\"ר", "זירא", "עיר", "עיר", "הסמוכה", "לבית", "הקברות", "ודרך", "דרך", "בית", "הקברות"]
def paragraph4 : List String := ["בשלמא", "דרך", "בית", "הקברות", "דזמנין", "דמתרמי", "בין", "השמשות", "ומקרו", "קברו", "בתל", "אלא", "עיר", "הסמוכה", "לבית", "הקברות", "כולהי", "לבית", "הקברות", "אזלי"]

def words : List String := paragraph3 ++ paragraph4
abbrev zeiraImpure (cityNearCemetery cemeteryPath : Bool) := cityNearCemetery || cemeteryPath
abbrev twilightBurial (onPath atTwilight : Bool) := onPath && atTwilight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-zera» then decide ((words.drop 24).take 1 = ["זירא"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 26).take 8 = ["עיר", "הסמוכה", "לבית", "הקברות", "ודרך", "דרך", "בית", "הקברות"]) ∧
    (zeiraImpure c p = false ↔ c = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 38).take 7 = ["דזמנין", "דמתרמי", "בין", "השמשות", "ומקרו", "קברו", "בתל"]) ∧
    (twilightBurial p t = true ↔ p = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.MoundNearTheCemetery
