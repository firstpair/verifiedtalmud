import VerifiedTalmud.Catalog
/-! 23b:19–20. The first flag says Rabbi Zeira’s edict from the verbal analogy of burning applies, the second that the remainder is the majority. Under the edict they do not nullify it even as the majority. The first flag says there are more spices than matza, the second that it is seasoned. It is fit matza, merely called seasoned, while the spices are not the larger part. -/
namespace Talmud.HandfulNotNullifiedAndSpicedMatza
open Catalog

def paragraph19 : List String := ["א\"ר", "זירא", "נאמרה", "הקטרה", "בקומץ", "ונאמרה", "הקטרה", "בשירים", "מה", "הקטרה", "האמורה", "בקומץ", "אין", "קומץ", "מבטל", "את", "חבירו", "אף", "הקטרה", "האמורה", "בשירים", "אין", "שירים", "מבטלין", "את", "הקומץ"]
def paragraph20 : List String := ["ת\"ש", "תיבלה", "בקצח", "בשומשמין", "ובכל", "מיני", "תבלין", "כשרה", "מצה", "היא", "אלא", "שנקראת", "מצה", "מתובלת", "קא", "סלקא", "דעתך", "דאפיש", "לה", "תבלין", "טפי", "ממצה"]

def words : List String := paragraph19 ++ paragraph20
abbrev nullified (zeiraEdict majority : Bool) := majority && !zeiraEdict
abbrev fitMatza (spicesMore seasoned : Bool) := !(spicesMore && seasoned)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["א\"ר", "זירא", "נאמרה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 21).take 5 = ["אין", "שירים", "מבטלין", "את", "הקומץ"]) ∧
    (nullified true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 33).take 7 = ["כשרה", "מצה", "היא", "אלא", "שנקראת", "מצה", "מתובלת"]) ∧
    (fitMatza s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HandfulNotNullifiedAndSpicedMatza
