import VerifiedTalmud.Catalog
/-! 5a:6–7. The first flag marks women whose time suffices; the second asks about retroactive impurity. Rav Yehuda reports this from Shmuel. They have no retroactive stain, but a stain does make them impure from then on. -/
namespace Talmud.StainsOfWomenWhoseTimeSuffices
open Catalog

def paragraph6 : List String := ["מני", "רבי", "חנינא", "בן", "אנטיגנוס", "היא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "חנינא", "בן", "אנטיגנוס", "כל", "הנשים", "כתמן", "טמא", "למפרע", "ונשים", "שאמרו", "חכמים", "דיין", "שעתן", "כתמן", "כראייתן", "חוץ", "מתינוקת", "שלא", "הגיע", "זמנה", "לראות", "שאפילו", "סדינין", "שלה", "מלוכלכין", "בדם", "אין", "חוששין", "לה"]
def paragraph7 : List String := ["ומי", "אית", "ליה", "לרבי", "חנינא", "כתם", "כלל", "והתניא", "כל", "הנשים", "כתמן", "טמא", "ונשים", "שאמרו", "חכמים", "דיין", "שעתן", "כתמן", "טמא", "ר'", "חנינא", "בן", "אנטיגנוס", "אומר", "נשים", "שאמרו", "חכמים", "דיין", "שעתן", "אין", "להן", "כתם", "מאי", "לאו", "אין", "להן", "כתם", "כלל", "לא", "אין", "להן", "כתם", "למפרע", "אבל", "יש", "להן", "כתם", "מכאן", "ולהבא"]

def words : List String := paragraph6 ++ paragraph7
abbrev stainImpure (timeSuffices retroactive : Bool) : Bool := !timeSuffices || !retroactive

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 2).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 16).take 12 = ["כל", "הנשים", "כתמן", "טמא", "למפרע", "ונשים", "שאמרו", "חכמים", "דיין", "שעתן", "כתמן", "כראייתן"]) ∧
    (stainImpure false r = true ∧ stainImpure true true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 80).take 11 = ["לא", "אין", "להן", "כתם", "למפרע", "אבל", "יש", "להן", "כתם", "מכאן", "ולהבא"]) ∧
    (stainImpure true false = true ∧ stainImpure true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StainsOfWomenWhoseTimeSuffices
