import VerifiedTalmud.Catalog
/-! 78a:18–19. The flags mark that the parents are Egyptian converts and that Scripture says “that are born to them”. With both, the generation is counted by birth, that is, from the mother. The flags mark that the mother converted while pregnant and that the child was born a Jew. The son needs immersion only if neither holds; her immersion counts for him. -/
namespace Talmud.EgyptianConvertsFollowTheMother
open Catalog

def paragraph18 : List String := ["אישתיק", "א\"ל", "דלמא", "שאני", "התם", "דכתיב", "אשר", "יולדו", "הכתוב", "תלאו", "בלידה", "א\"ל", "קרקפנא", "חזיתיה", "לרישך", "ביני", "עמודי", "כי", "אמר", "רבי", "יוחנן", "להא", "שמעתא"]
def paragraph19 : List String := ["טעמא", "דכתיב", "אשר", "יולדו", "הא", "בעלמא", "בתר", "אבוה", "שדינן", "ליה", "אלא", "הא", "דאמר", "רבא", "נכרית", "מעוברת", "שנתגיירה", "בנה", "אין", "צריך", "טבילה", "אמאי", "אין", "צריך", "טבילה"]

def words : List String := paragraph18 ++ paragraph19
abbrev followsMother (egyptianConvert bornWritten : Bool) : Bool := egyptianConvert && bornWritten
abbrev sonNeedsImmersion (motherConvertedPregnant bornJewish : Bool) : Bool := !motherConvertedPregnant && !bornJewish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רבי", "יוחנן"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["רבא"]) else
  false

theorem textualCase (e b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["הכתוב", "תלאו", "בלידה"]) ∧
    (followsMother e b = true ↔ e = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (m j : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 7 = ["נכרית", "מעוברת", "שנתגיירה", "בנה", "אין", "צריך", "טבילה"]) ∧
    (sonNeedsImmersion m j = true ↔ m = false ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases j <;> decide

end Talmud.EgyptianConvertsFollowTheMother
