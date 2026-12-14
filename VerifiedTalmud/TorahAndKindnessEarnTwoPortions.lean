import VerifiedTalmud.Catalog
/-! 17a:8–10. Rabbi Yoḥanan, citing Rabbi Shimon ben Yoḥai, counts two: Joseph’s and Issachar’s. The flags mark Torah and acts of kindness. Joseph is the ox of the verse and Issachar the donkey; both together earn both portions. -/
namespace Talmud.TorahAndKindnessEarnTwoPortions
open Catalog

def paragraph8 : List String := ["א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יוחאי", "מאי", "דכתיב", "(ישעיהו", "לב,", "כ)", "אשריכם", "זורעי", "על", "כל", "מים", "משלחי", "רגל", "השור", "והחמור", "כל", "העוסק", "בתורה", "ובגמילות", "חסדים", "זוכה", "לנחלת", "שני", "שבטים"]
def paragraph9 : List String := ["שנאמר", "אשריכם", "זורעי", "ואין", "זריעה", "אלא", "צדקה", "שנאמר", "(הושע", "י,", "יב)", "זרעו", "לכם", "לצדקה", "וקצרו", "לפי", "חסד", "ואין", "מים", "אלא", "תורה", "שנאמר", "(ישעיהו", "נה,", "א)", "הוי", "כל", "צמא", "לכו", "למים"]
def paragraph10 : List String := ["וזוכה", "לנחלת", "שני", "שבטים", "זוכה", "לכילה", "כיוסף", "דכתיב", "(בראשית", "מט,", "כב)", "בן", "פורת", "יוסף", "בנות", "צעדה", "עלי", "שור", "וזוכה", "לנחלת", "יששכר", "דכתיב", "(בראשית", "מט,", "יד)", "יששכר", "חמור", "גרם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev portions (joseph issachar : Nat) : Nat := joseph + issachar
abbrev inherits (torah kindness : Bool) := torah && kindness

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["בן", "יוחאי"]) else
  if p = «joseph» then decide ((words.drop 72).take 2 = ["יוסף", "בנות"]) else
  if p = «issachar» then decide ((words.drop 84).take 2 = ["יששכר", "חמור"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «joseph» = true ∧
     inPassage «issachar» = true ∧
     (words.drop 25).take 4 = ["זוכה", "לנחלת", "שני", "שבטים"]) ∧
    (portions 1 1 = 2 ∧ portions n 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold portions
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «joseph» = true ∧
     inPassage «issachar» = true ∧
     (words.drop 77).take 3 = ["וזוכה", "לנחלת", "יששכר"]) ∧
    (inherits true true = true ∧ inherits t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TorahAndKindnessEarnTwoPortions
