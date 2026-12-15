import VerifiedTalmud.Catalog
/-! 52b:6–8. First flag: he said these; second: he said that I will not taste. Rami bar Ḥama asks which word is decisive; the Gemara reasons that these is decisive and I will not taste adds nothing by itself. Kind 0 is the produce, 1 what is exchanged for it, 2 what grows from it, 3 what comes out of it; the flag marks the vow konam these fruits upon me. Exchanges and growths are forbidden, and the inference is that what comes out of them is permitted. -/
namespace Talmud.TheseOrIWillNotTaste
open Catalog

def paragraph6 : List String := ["גמ׳", "בעי", "רמי", "בר", "חמא", "אלו", "דוקא", "או", "שאיני", "טועם", "דוקא"]
def paragraph7 : List String := ["אי", "ס\"ד", "אלו", "דוקא", "שאיני", "טועם", "למ\"ל", "הא", "קמ\"ל", "דאע\"ג", "דאמר", "שאיני", "טועם", "אי", "דאמר", "אלו", "מיתסר", "ואי", "לא", "לא"]
def paragraph8 : List String := ["אמר", "רבא", "ת\"ש", "קונם", "פירות", "האלו", "עלי", "קונם", "הן", "לפי", "אסור", "בחילופיהן", "ובגידוליהן", "הא", "ביוצא", "מהן", "מותר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev forbidsProducts (saidThese saidTaste : Bool) : Bool := saidThese
abbrev forbiddenKind (kind : Nat) (konamOnMe : Bool) : Bool := konamOnMe && decide (kind ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 31).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 7 = ["אי", "דאמר", "אלו", "מיתסר", "ואי", "לא", "לא"]) ∧
    (forbidsProducts true t = true ∧ forbidsProducts false true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 10 = ["קונם", "פירות", "האלו", "עלי", "קונם", "הן", "לפי", "אסור", "בחילופיהן", "ובגידוליהן"]) ∧
    (forbiddenKind 1 true = true ∧ forbiddenKind 2 true = true ∧ forbiddenKind 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheseOrIWillNotTaste
