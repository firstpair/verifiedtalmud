import VerifiedTalmud.Catalog
/-! 46b:8–9. The first flag marks that sprinkling overrides Shabbat, the second that slaughter is forbidden by Torah law; if sprinkling does not override, slaughter surely does not. The first flag marks a rabbinic rest, the second the received tradition; sprinkling, a rabbinic rest, does not override Shabbat. -/
namespace Talmud.SprinklingThatEliezerForgot
open Catalog

def paragraph8 : List String := ["דתנן", "השיב", "ר\"ע", "או", "חילוף", "ומה", "הזאה", "שהיא", "משום", "שבות", "אינה", "דוחה", "השבת", "שחיטה", "שהיא", "דאורייתא", "לא", "כ\"ש"]
def paragraph9 : List String := ["התם", "ר'", "אליעזר", "גמריה", "ואייקר", "ליה", "תלמודא", "ואתא", "ר\"ע", "לאדכוריה", "והיינו", "דא\"ל", "רבי", "אל", "תכפירני", "בשעת", "הדין", "כך", "מקובל", "אני", "ממך", "הזאה", "שבות", "ואינה", "דוחה", "את", "השבת"]

def words : List String := paragraph8 ++ paragraph9
abbrev slaughterOverrides (sprinklingOverrides slaughterIsTorahLaw : Bool) := sprinklingOverrides || !slaughterIsTorahLaw
abbrev sprinklingOverrides (rabbinicRest tradition : Bool) := !rabbinicRest && tradition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 3 = ["השיב", "ר\"ע", "או"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 3 = ["ר'", "אליעזר", "גמריה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 7 = ["ומה", "הזאה", "שהיא", "משום", "שבות", "אינה", "דוחה"]) ∧
    (slaughterOverrides false t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 6 = ["הזאה", "שבות", "ואינה", "דוחה", "את", "השבת"]) ∧
    (sprinklingOverrides true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SprinklingThatEliezerForgot
