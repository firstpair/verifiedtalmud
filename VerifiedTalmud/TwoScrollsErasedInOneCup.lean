import VerifiedTalmud.Catalog
/-! 18a:3–4. The first flag marks that each scroll was erased for its own woman, the second that the waters were mixed. He asks whether erasing for her is needed beyond writing for her; the model takes the stricter side. The flags are as before. Each would then drink water not wholly her own; the model again takes the stricter side, and the question is left open. -/
namespace Talmud.TwoScrollsErasedInOneCup
open Catalog

def paragraph3 : List String := ["בעי", "רבא", "כתב", "ב'", "מגילות", "לשתי", "סוטות", "ומחקן", "לתוך", "כוס", "אחד", "מהו", "כתיבה", "לשמה", "בעינן", "והאיכא", "או", "דילמא", "בעינן", "נמי", "מחיקה", "לשמה"]
def paragraph4 : List String := ["ואם", "תמצא", "לומר", "בעינן", "נמי", "מחיקה", "לשמה", "מחקן", "בב'", "כוסות", "וחזר", "ועירבן", "מהו", "מחיקה", "לשמה", "בעינן", "והאיכא", "או", "דילמא", "הא", "לאו", "דידה", "קא", "שתיא", "והא", "לאו", "דידה", "קא", "שתיא"]

def words : List String := paragraph3 ++ paragraph4
abbrev validWater (eraseForHer mixed : Bool) : Bool := eraseForHer && !mixed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["כתיבה", "לשמה", "בעינן", "והאיכא"]) ∧
    (validWater false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 5 = ["הא", "לאו", "דידה", "קא", "שתיא"]) ∧
    (validWater e true = false ∧ validWater true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoScrollsErasedInOneCup
