import VerifiedTalmud.Catalog
/-! 112b:8–10. He testified that a deaf woman whom her father married off (as a minor) leaves with a bill of divorce. The flags mark marriage by her father and deafness. The widow falls to the competent brother, who is married to her sister; she goes free as his wife’s sister. The flags mark her being his wife’s sister and the brother’s death. -/
namespace Talmud.DeafWifeMarriedOffByHerFather
open Catalog

def paragraph8 : List String := ["העיד", "רבי", "יוחנן", "בן", "גודגדא", "על", "החרשת", "שהשיאה", "אביה", "שהיא", "יוצאה", "בגט", "אמרו", "לו", "אף", "זו", "כיוצא", "בה"]
def paragraph9 : List String := ["ב'", "אחין", "חרשין", "נשואין", "לב'", "אחיות", "חרשות", "או", "לשתי", "אחיות", "פקחות", "או", "לשתי", "אחיות", "אחת", "חרשת", "ואחת", "פקחת", "או", "ב'", "אחיות", "חרשות", "נשואין", "לשני", "אחין", "פקחין", "או", "לשני", "אחין", "חרשין", "או", "לשני", "אחין", "אחד", "חרש", "ואחד", "פקח", "הרי", "אלו", "פטורין", "מן", "החליצה", "ומן", "הייבום", "ואם", "היו", "נכריות", "יכנוסו", "ואם", "רצו", "להוציא", "יוציאו"]
def paragraph10 : List String := ["שני", "אחין", "אחד", "חרש", "ואחד", "פקח", "נשואין", "לשתי", "אחיות", "פקחות", "מת", "חרש", "בעל", "הפקחת", "מה", "יעשה", "פקח", "בעל", "הפקחת", "תצא", "משום", "אחות", "אשה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev divorcedByGet (marriedByFather deaf : Bool) : Bool := !deaf || marriedByFather
abbrev leaves (wifesSister brotherDied : Bool) : Bool := wifesSister && brotherDied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 1).take 4 = ["רבי", "יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 0).take 9 = ["העיד", "רבי", "יוחנן", "בן", "גודגדא", "על", "החרשת", "שהשיאה", "אביה"]) ∧
    (divorcedByGet true true = true ∧ divorcedByGet false true = false ∧ divorcedByGet f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 89).take 4 = ["תצא", "משום", "אחות", "אשה"]) ∧
    (leaves true true = true ∧ leaves false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeafWifeMarriedOffByHerFather
