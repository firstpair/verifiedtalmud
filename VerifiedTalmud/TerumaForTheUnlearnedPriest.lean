import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:4–5. The verse gives the portion to those who hold fast to the Torah. Rabbi Yonatan is taken as ben Elazar, the teacher of Rabbi Shmuel bar Naḥmani. As it is unknown whether a lion will maul its prey, so it is unknown whether he will eat it in purity. -/
namespace Talmud.TerumaForTheUnlearnedPriest
open Catalog

def paragraph4 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "מניין", "שאין", "נותנין", "תרומה", "לכהן", "עם", "הארץ", "שנאמר", "(דברי", "הימים", "ב", "לא,", "ד)", "ויאמר", "לעם", "ליושבי", "ירושלים", "לתת", "מנת", "(לכהנים", "ולוים)", "למען", "יחזקו", "בתורת", "ה'", "כל", "המחזיק", "בתורת", "ה'", "יש", "לו", "מנת", "ושאינו", "מחזיק", "בתורת", "ה'", "אין", "לו", "מנת"]
def paragraph5 : List String := ["אמר", "רב", "אחא", "בר", "אדא", "אמר", "רב", "יהודה", "כל", "הנותן", "תרומה", "לכהן", "עם", "הארץ", "כאילו", "נותנה", "לפני", "ארי", "מה", "ארי", "ספק", "דורס", "ואוכל", "ספק", "אינו", "דורס", "ואוכל", "אף", "כהן", "עם", "הארץ", "ספק", "אוכלה", "בטהרה", "ספק", "אוכלה", "בטומאה"]

def words : List String := paragraph4 ++ paragraph5
abbrev hasPortion (priest holdsToTorah : Bool) := priest && holdsToTorah
abbrev doubtful (unlearned knownPure : Bool) := unlearned && !knownPure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 4).take 3 = ["אמר", "רבי", "יונתן"]) else
  if p = «rav-aha-b-adda» then decide ((words.drop 47).take 4 = ["רב", "אחא", "בר", "אדא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 51).take 4 = ["אמר", "רב", "יהודה", "כל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rav-aha-b-adda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 6 = ["שאין", "נותנין", "תרומה", "לכהן", "עם", "הארץ"]) ∧
    (hasPortion true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rav-aha-b-adda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 77).take 6 = ["ספק", "אוכלה", "בטהרה", "ספק", "אוכלה", "בטומאה"]) ∧
    (doubtful true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TerumaForTheUnlearnedPriest
