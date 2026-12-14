import VerifiedTalmud.Catalog
/-! 24b:2–3. The flags mark that he already married her and that the suspicion concerned a married woman. A freed maidservant or a convert stays with him; a married woman removed from her husband is taken from him even after he married her. The flags mark an ulterior motive (marriage, the royal table, King Solomon’s servants) and Rabbi Neḥemya’s view. On his view such converts are not converts; the mishna, which treats the convert as valid, differs. -/
namespace Talmud.MarryingASuspectedConvert
open Catalog

def paragraph2 : List String := ["מתני׳", "הנטען", "על", "השפחה", "ונשתחררה", "או", "על", "העובדת", "כוכבים", "ונתגיירה", "הרי", "זה", "לא", "יכנוס", "ואם", "כנס", "אין", "מוציאין", "מידו", "הנטען", "על", "אשת", "איש", "והוציאוה", "מתחת", "ידו", "אע\"פ", "שכנס", "יוציא:"]
def paragraph3 : List String := ["גמ׳", "הא", "גיורת", "מיהא", "הויא", "ורמינהי", "אחד", "איש", "שנתגייר", "לשום", "אשה", "ואחד", "אשה", "שנתגיירה", "לשום", "איש", "וכן", "מי", "שנתגייר", "לשום", "שולחן", "מלכים", "לשום", "עבדי", "שלמה", "אינן", "גרים", "דברי", "ר'", "נחמיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev removed (married adulteryCase : Bool) : Bool := married && adulteryCase
abbrev validConvert (ulterior nehemyaView : Bool) : Bool := !(ulterior && nehemyaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 58).take 1 = ["נחמיה"]) else
  if p = «king-solomon» then decide ((words.drop 52).take 2 = ["עבדי", "שלמה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 14).take 5 = ["ואם", "כנס", "אין", "מוציאין", "מידו"]) ∧
    (removed true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 45).take 6 = ["וכן", "מי", "שנתגייר", "לשום", "שולחן", "מלכים"]) ∧
    (validConvert true n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MarryingASuspectedConvert
