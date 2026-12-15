import VerifiedTalmud.Catalog
/-! 34a:2–3. Rabbi Elazar bar Yannai says in the name of Rabbi Elazar ben Antigonos that it needs an examination. The flag marks trampling. Rabbi Yirmeya asked Rabbi Zeira whether one may slaughter it on a Festival, given the concern about its condition. -/
namespace Talmud.TrampledFowlOnAFestival
open Catalog

def paragraph2 : List String := ["תנן", "התם", "דרסה", "או", "שטרפה", "בכותל", "או", "שרצצתה", "בהמה", "ומפרכסת", "ושהתה", "מעת", "לעת", "ושחטה", "כשרה", "א\"ר", "אלעזר", "בר", "ינאי", "משום", "ר'", "אלעזר", "בן", "אנטיגנוס", "צריכה", "בדיקה"]
def paragraph3 : List String := ["בעא", "מיניה", "ר'", "ירמיה", "מרבי", "זירא", "מהו", "לשחטה", "ביום", "טוב", "מי", "מחזקינן", "רעותא", "ביום", "טוב", "או", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsCheck (p : Person) (trampled : Bool) : Bool := decide (p = «rebbi-eleazar-b-antigonos») && trampled
abbrev asked (a b : Person) : Bool := decide (a = «rabbi-yirmeyah») && decide (b = «rav-zera»)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-rebbi-yannai» then decide ((words.drop 16).take 3 = ["אלעזר", "בר", "ינאי"]) else
  if p = «rebbi-eleazar-b-antigonos» then decide ((words.drop 20).take 4 = ["ר'", "אלעזר", "בן", "אנטיגנוס"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 28).take 2 = ["ר'", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 30).take 2 = ["מרבי", "זירא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 19).take 7 = ["משום", "ר'", "אלעזר", "בן", "אנטיגנוס", "צריכה", "בדיקה"]) ∧
    (needsCheck «rebbi-eleazar-b-antigonos» t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 26).take 10 = ["בעא", "מיניה", "ר'", "ירמיה", "מרבי", "זירא", "מהו", "לשחטה", "ביום", "טוב"]) ∧
    (asked «rabbi-yirmeyah» «rav-zera» = true ∧ asked «rav-zera» «rabbi-yirmeyah» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrampledFowlOnAFestival
