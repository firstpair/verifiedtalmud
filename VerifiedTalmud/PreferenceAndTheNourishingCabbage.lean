import VerifiedTalmud.Catalog
/-! 39a:4–7. True denotes cabbage first. The initial account gives priority to the more specific blessing and otherwise follows the preferred poultry. The second uses nourishment. Hold poultry as the favorite and cabbage as the more nourishing option in Bar Kappara’s episode. -/
namespace Talmud.PreferenceAndTheNourishingCabbage
open Catalog

def paragraph4 : List String := ["נימא", "כתנאי", "דהנהו", "תרי", "תלמידי", "דהוו", "יתבי", "קמיה", "דבר", "קפרא", "הביאו", "לפניו", "כרוב", "ודורמסקין", "ופרגיות", "נתן", "בר", "קפרא", "רשות", "לאחד", "מהן", "לברך", "קפץ", "וברך", "על", "הפרגיות", "לגלג", "עליו", "חבירו", "כעס", "בר", "קפרא", "אמר", "לא", "על", "המברך", "אני", "כועס", "אלא", "על", "המלגלג", "אני", "כועס", "אם", "חבירך", "דומה", "כמי", "שלא", "טעם", "טעם", "בשר", "מעולם", "אתה", "על", "מה", "לגלגת", "עליו", "חזר", "ואמר", "לא", "על", "המלגלג", "אני", "כועס", "אלא", "על", "המברך", "אני", "כועס", "ואמר", "אם", "חכמה", "אין", "כאן", "זקנה", "אין", "כאן"]
def paragraph5 : List String := ["תנא", "ושניהם", "לא", "הוציאו", "שנתן"]
def paragraph6 : List String := ["מאי", "לאו", "בהא", "קא", "מיפלגי", "דמברך", "סבר", "שלקות", "ופרגיות", "שהכל", "נהיה", "בדברו", "הלכך", "חביב", "עדיף", "ומלגלג", "סבר", "שלקות", "ב\"פ", "האדמה", "פרגיות", "שהכל", "נהיה", "בדברו", "הלכך", "פירא", "עדיף"]
def paragraph7 : List String := ["לא", "דכ\"ע", "שלקות", "ופרגיות", "שהכל", "נהיה", "בדברו", "והכא", "בהאי", "סברא", "קא", "מיפלגי", "מר", "סבר", "חביב", "עדיף", "ומר", "סבר", "כרוב", "עדיף", "דזיין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev initialAccount (specific : Bool) := specific
abbrev alternativeAccount (nourishment : Bool) := nourishment

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 16).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (s n : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 94).take 3 = ["הלכך", "חביב", "עדיף"] ∧
     (words.drop 106).take 3 = ["הלכך", "פירא", "עדיף"]) ∧
    (initialAccount s = alternativeAccount n ↔ s = n) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 109).take 7 = ["לא", "דכ\"ע", "שלקות", "ופרגיות", "שהכל", "נהיה", "בדברו"] ∧
     (words.drop 121).take 9 = ["מר", "סבר", "חביב", "עדיף", "ומר", "סבר", "כרוב", "עדיף", "דזיין"]) ∧
    (initialAccount false ≠ alternativeAccount n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PreferenceAndTheNourishingCabbage
