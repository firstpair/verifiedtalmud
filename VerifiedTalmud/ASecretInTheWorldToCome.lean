import VerifiedTalmud.Catalog
/-! 14a:2. Rav Naḥman bar Yitzḥak reads the verse as a blessing for those who humble themselves over Torah. The predicate tracks only the promise expressed here. The discipline occurs in this world and the promised revelation belongs to the world to come. -/
namespace Talmud.ASecretInTheWorldToCome
open Catalog

def words : List String := ["ורב", "נחמן", "בר", "יצחק", "אמר", "אשר", "קומטו", "לברכה", "הוא", "דכתיב", "אלו", "תלמידי", "חכמים", "שמקמטין", "עצמן", "על", "דברי", "תורה", "בעולם", "הזה", "הקב\"ה", "מגלה", "להם", "סוד", "לעולם", "הבא", "שנאמר", "(איוב", "כב,", "טז)", "נהר", "יוצק", "יסודם"]

abbrev promise (scholar humble future : Bool) := scholar && humble && future

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["ורב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 11).take 9 = ["תלמידי", "חכמים", "שמקמטין", "עצמן", "על", "דברי", "תורה", "בעולם", "הזה"]) ∧
    (promise true h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 21).take 5 = ["מגלה", "להם", "סוד", "לעולם", "הבא"]) ∧
    (promise s h false = false ∧ promise true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.ASecretInTheWorldToCome
