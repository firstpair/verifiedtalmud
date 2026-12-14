import VerifiedTalmud.Catalog
/-! 52b:11–12. Rabbi Yehuda reported the incident; the Sages replied that it was when the man had vowed “this meat”, since what is vowed and mixed into something else forbids it where it imparts flavor. The first flag says he vowed “this”, the second that the meat gave flavor. The word “these” certainly counts, so what comes out of the produce is forbidden; the dilemma remains only about “that I will not taste”, which the model leaves unresolved and does not count. -/
namespace Talmud.TarfonEggsCookedWithMeat
open Catalog

def paragraph11 : List String := ["ת\"ש", "אמר", "ר'", "יהודה", "מעשה", "ואסר", "רבי", "טרפון", "עלי", "ביצים", "שנתבשלו", "עמו", "אמרו", "לו", "אימתי", "בזמן", "שאמר", "בשר", "זה", "עלי", "שהנודר", "מן", "הדבר", "ונתערב", "באחר", "ויש", "בו", "בנותן", "טעם", "הרי", "זה", "אסור"]
def paragraph12 : List String := ["באלו", "לא", "קא", "מיבעיא", "לן", "דדוקא", "הוא", "כי", "מיבעיא", "לן", "בשאיני", "טועם", "דוקא", "או", "לאו", "דוקא"]

def words : List String := paragraph11 ++ paragraph12
abbrev forbiddenMix (saidThis flavorGiven : Bool) : Bool := saidThis && flavorGiven
abbrev derivativeForbidden (saidThese saidTaste : Bool) : Bool := saidThese

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 4 = ["אמר", "ר'", "יהודה", "מעשה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 5).take 3 = ["ואסר", "רבי", "טרפון"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 15).take 5 = ["בזמן", "שאמר", "בשר", "זה", "עלי"]) ∧
    (forbiddenMix true true = true ∧ forbiddenMix false f = false ∧ forbiddenMix s false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 32).take 7 = ["באלו", "לא", "קא", "מיבעיא", "לן", "דדוקא", "הוא"]) ∧
    (derivativeForbidden true t = true ∧ derivativeForbidden false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TarfonEggsCookedWithMeat
