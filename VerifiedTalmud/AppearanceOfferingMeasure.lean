import VerifiedTalmud.Catalog
/-! 7a:2–3. The flags mark an upper and a lower measure. Both views deny an upper one. Count in silver ma’a. The dispute of Rabbi Yoḥanan and Reish Lakish that follows concerns the meaning of the term. -/
namespace Talmud.AppearanceOfferingMeasure
open Catalog

def paragraph2 : List String := ["א\"ר", "יוחנן", "כסבורין", "אנו", "לומר", "הראיון", "אין", "לו", "שיעור", "למעלה", "אבל", "יש", "לו", "שיעור", "למטה", "עד", "שבא", "ר'", "אושעיא", "ברבי", "ולימד", "הראיון", "אין", "לו", "שיעור", "לא", "למעלה", "ולא", "למטה", "אבל", "חכמים", "אומרים", "הראייה", "מעה", "כסף", "והחגיגה", "שתי", "כסף"]
def paragraph3 : List String := ["מאי", "הראיון", "רבי", "יוחנן", "אמר", "ראיית", "פנים", "בעזרה", "וריש", "לקיש", "אמר", "ראיית", "פנים", "בקרבן"]

def words : List String := paragraph2 ++ paragraph3
abbrev early (hasMax hasMin : Bool) := !hasMax && hasMin
abbrev taught (hasMax hasMin : Bool) := !hasMax && !hasMin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 18).take 2 = ["אושעיא", "ברבי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 46).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (x n m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 9 = ["אין", "לו", "שיעור", "למעלה", "אבל", "יש", "לו", "שיעור", "למטה"] ∧
     (words.drop 22).take 7 = ["אין", "לו", "שיעור", "לא", "למעלה", "ולא", "למטה"]) ∧
    ((early x n = true ∧ taught x m = true) → n ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases n <;> cases m <;> decide

theorem consequence (r h : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 6 = ["הראייה", "מעה", "כסף", "והחגיגה", "שתי", "כסף"]) ∧
    (r = 1 → h = 2 → h = 2*r ∧ r < h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AppearanceOfferingMeasure
