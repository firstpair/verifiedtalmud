import VerifiedTalmud.Catalog
/-! 59a:4–5, 59a:6, 59a:11. Ravina distinguishes imposing a rabbinic limit from choosing a measurement under that limit. If definite excess implies possible excess, the lenient measurement adds exactly uncertain points and still excludes definite excess. Compare this case with the requirement to leave out an area discussed next by Rabbi Yehuda and Rabbi Shimon. Abstract from their sizes. For multiple entrances the original private status removes that requirement. Complete the sentence across the folio. In the case with no reserved section, the teaching supplies the single entrance as a separate sufficient condition. This is confined to the listed cases. -/
namespace Talmud.StrictInstitutionLenientSurvey
open Catalog

def paragraph4 : List String := ["שלא", "אמרו", "חכמים", "את", "הדבר", "להחמיר", "אלא", "להקל:", "והתניא", "לא", "אמרו", "חכמים", "את", "הדבר", "להקל", "אלא", "להחמיר"]
def paragraph5 : List String := ["אמר", "רבינא", "לא", "להקל", "על", "דברי", "תורה", "אלא", "להחמיר", "על", "דברי", "תורה", "ותחומין", "דרבנן:"]
def paragraph6 : List String := ["מתני׳", "עיר", "של", "יחיד", "ונעשית", "של", "רבים", "מערבין", "את", "כולה"]
def paragraph11 : List String := ["היתה", "של", "רבים", "והרי", "היא", "של", "רבים"]
def context59ap7 : List String := ["ושל", "רבים", "ונעשית", "של", "יחיד", "אין", "מערבין", "את", "כולה", "אא\"כ", "עשה", "חוצה", "לה", "כעיר", "חדשה", "שביהודה", "שיש", "בה", "חמשים", "דיורין", "דברי", "רבי", "יהודה", "ר\"ש", "אומר", "ג'", "חצירות", "של", "שני", "בתים:"]
def context59bp1 : List String := ["ואין", "לה", "אלא", "פתח", "אחד", "מערבין", "את", "כולה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph11

def allowed (outsideCertain outsidePossible : Bool) := (!outsideCertain,!outsidePossible)
def whole (originallyPrivate onlyGate reservedArea : Bool) :=
  originallyPrivate || onlyGate || reservedArea

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 17).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context59ap7.drop 20).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context59ap7.drop 23).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem twoBaselines (c p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 8 = ["שלא", "אמרו", "חכמים", "את", "הדבר", "להחמיר", "אלא", "להקל:"] ∧
     (words.drop 19).take 12 = ["לא", "להקל", "על", "דברי", "תורה", "אלא", "להחמיר", "על", "דברי", "תורה", "ותחומין", "דרבנן:"]) ∧
    ((c = true → p = true) → ((allowed c p = (true,false) ↔ p = true ∧ c = false) ∧ allowed true p ≠ (true,true))) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem origin (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 9 = ["עיר", "של", "יחיד", "ונעשית", "של", "רבים", "מערבין", "את", "כולה"]) ∧
    (whole true false r = true ∧ (whole true false r ≠ whole false false r ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem gate (one r : Bool) :
    ((context59bp1.drop 0).take 8 = ["ואין", "לה", "אלא", "פתח", "אחד", "מערבין", "את", "כולה"] ∧
     (words.drop 41).take 7 = ["היתה", "של", "רבים", "והרי", "היא", "של", "רבים"]) ∧
    ((whole false one false = true ↔ one = true) ∧ whole false true r = whole true false r) := by
  refine ⟨by decide, ?_⟩
  cases one <;> cases r <;> decide

end Talmud.StrictInstitutionLenientSurvey
