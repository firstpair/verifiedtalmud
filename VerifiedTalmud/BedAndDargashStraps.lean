import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56b:2–5. Both are strapped through the frame itself. The second flag marks straps that pass through loops rather than slits. A bed with protruding posts is only stood on its side, and the ruling follows Rabban Shimon ben Gamliel that a dargash is not overturned. -/
namespace Talmud.BedAndDargashStraps
open Catalog

def paragraph2 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "דתניא", "רשב\"ג", "אומר", "דרגש", "מתיר", "קרביטיו", "והוא", "נופל", "מאליו", "ואי", "דרגש", "ערסא", "דגדא", "הוא", "קרביטין", "מי", "אית", "ליה", "כי", "אתא", "רבין", "אמר", "שאילתיה", "לההוא", "מרבנן", "ורב", "תחליפא", "בר", "מערבא", "שמיה", "דהוה", "שכיח", "בשוקא", "דצלעי", "ואמר", "לי", "מאי", "דרגש", "ערסא", "דצלא"]
def paragraph3 : List String := ["איתמר", "איזהו", "מטה", "ואיזהו", "דרגש", "אמר", "רבי", "ירמיה", "מטה", "מסרגין", "אותה", "על", "גבה", "דרגש", "מסרגין", "אותו", "מגופו", "מיתיבי", "כלי", "עץ", "מאימתי", "מקבלין", "טומאה", "המטה", "והעריסה", "משישופם", "בעור", "הדג", "ואי", "מטה", "מסתרגת", "על", "גבה", "למה", "לי", "שיפת", "עור", "הדג"]
def paragraph4 : List String := ["אלא", "הא", "והא", "מגופן", "מטה", "אעולי", "ואפוקי", "בבזיני", "דרגש", "אעולי", "ואפוקי", "באבקתא"]
def paragraph5 : List String := ["א\"ר", "יעקב", "בר", "אחא", "אמר", "רבי", "מטה", "שנקליטיה", "יוצאין", "זוקפה", "ודיו", "א\"ר", "יעקב", "בר", "אידי", "אמר", "ר'", "יהושע", "בן", "לוי", "הלכה", "כרשב\"ג:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev dargash (throughFrame loops : Bool) := throughFrame && loops
abbrev overturned (postsProtrude isDargash : Bool) := !postsProtrude && !isDargash

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 25).take 1 = ["רבין"]) else
  if p = «rav-tahlifa-b-maarava» then decide ((words.drop 31).take 3 = ["תחליפא", "בר", "מערבא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 52).take 1 = ["ירמיה"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 96).take 3 = ["יעקב", "בר", "אחא"]) else
  if p = «rabi» then decide ((words.drop 99).take 3 = ["אמר", "רבי", "מטה"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 107).take 3 = ["יעקב", "בר", "אידי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 112).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (f l : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 87).take 8 = ["מטה", "אעולי", "ואפוקי", "בבזיני", "דרגש", "אעולי", "ואפוקי", "באבקתא"]) ∧
    (dargash f l = true ↔ f = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (p d : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 101).take 5 = ["מטה", "שנקליטיה", "יוצאין", "זוקפה", "ודיו"]) ∧
    (overturned p d = true ↔ p = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.BedAndDargashStraps
