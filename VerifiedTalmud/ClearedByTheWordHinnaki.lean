import VerifiedTalmud.Catalog
/-! 36a:28–29. The first flag marks Rabbi Meir’s demand that both outcomes of a condition be stated; the second that the sota passage states both. The first flag marks inferring the positive from the negative, which Rabbi Meir rejects; the second marks an explicit word in the verse. Rabbi Tanḥum bar Ḥakhinai is linked to the catalog entry spelled Tanchum b. Chanilai. -/
namespace Talmud.ClearedByTheWordHinnaki
open Catalog

def paragraph28 : List String := ["הרי", "סוטה", "דאיסורא", "הוא"]
def paragraph29 : List String := ["ואמר", "ר'", "תנחום", "בר", "חכינאי", "(במדבר", "ה,", "יט)", "הנקי", "כתיב", "טעמא", "דכתיב", "הנקי", "הא", "לאו", "הכי", "מכלל", "לאו", "אתה", "שומע", "הן", "לא", "אמרינן"]

def words : List String := paragraph28 ++ paragraph29
abbrev objection (meirRequiresBoth sotaStatesBoth : Bool) := meirRequiresBoth && !sotaStatesBoth
abbrev positiveInferred (fromNegative explicitWord : Bool) := fromNegative || explicitWord

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum-b-chanilai» then decide ((words.drop 6).take 3 = ["תנחום", "בר", "חכינאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     (words.drop 0).take 4 = ["הרי", "סוטה", "דאיסורא", "הוא"]) ∧
    (objection true s = !s ∧ objection false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     (words.drop 12).take 2 = ["הנקי", "כתיב"]) ∧
    (positiveInferred false e = e ∧ positiveInferred true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ClearedByTheWordHinnaki
