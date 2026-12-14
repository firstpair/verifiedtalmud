import VerifiedTalmud.Catalog
/-! 49a:2–3. Rabbi Abba requires thanks at the beginning and the end and sets one as the minimum. The flags record covenant and Torah in the blessing of the land and the kingdom of the house of David in the blessing for Jerusalem. -/
namespace Talmud.LandBlessingElements
open Catalog

def paragraph2 : List String := ["ר'", "אבא", "אומר", "צריך", "שיאמר", "בה", "הודאה", "תחלה", "וסוף", "והפוחת", "לא", "יפחות", "מא'", "וכל", "הפוחת", "מא'", "הרי", "זה", "מגונה"]
def paragraph3 : List String := ["וכל", "החותם", "מנחיל", "ארצות", "בברכת", "הארץ", "ומושיע", "את", "ישראל", "בבונה", "ירושלים", "הרי", "זה", "בור", "וכל", "שאינו", "אומר", "ברית", "ותורה", "בברכת", "הארץ", "ומלכות", "בית", "דוד", "בבונה", "ירושלים", "לא", "יצא", "ידי", "חובתו"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfilled (covenant torah kingship : Bool) := covenant && torah && kingship

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 1 = ["אבא"]) else
  if p = «king-david» then decide ((words.drop 42).take 1 = ["דוד"]) else
  false

theorem textualCase (full k : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 3).take 9 = ["צריך", "שיאמר", "בה", "הודאה", "תחלה", "וסוף", "והפוחת", "לא", "יפחות"]) ∧
    (full = 2 → 1 ≤ k → k ≤ full → k = 1 ∨ k = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c t k : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 33).take 16 = ["וכל", "שאינו", "אומר", "ברית", "ותורה", "בברכת", "הארץ", "ומלכות", "בית", "דוד", "בבונה", "ירושלים", "לא", "יצא", "ידי", "חובתו"]) ∧
    (fulfilled c t k = true ↔ c = true ∧ t = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> cases k <;> decide

end Talmud.LandBlessingElements
