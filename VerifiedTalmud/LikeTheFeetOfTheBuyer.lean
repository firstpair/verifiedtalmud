import VerifiedTalmud.Catalog
/-! 37b:1. Even though it was handed over only on the Festival, it walks within the buyer’s limit. The first flag is that it was bought before the Festival; the second that it was delivered on the Festival. It is like the feet of the shepherd, even if handed over only on the Festival. The first flag is that it was handed to the shepherd; the second that this happened on the Festival. -/
namespace Talmud.LikeTheFeetOfTheBuyer
open Catalog

def words : List String := ["דלא", "כר'", "דוסא", "דתניא", "ר'", "דוסא", "אומר", "ואמרי", "לה", "אבא", "שאול", "אומר", "הלוקח", "בהמה", "מחברו", "מערב", "יו\"ט", "אע\"פ", "שלא", "מסרה", "לו", "אלא", "ביו\"ט", "הרי", "היא", "כרגלי", "הלוקח", "והמוסר", "בהמה", "לרועה", "אע\"פ", "שלא", "מסרה", "לו", "אלא", "ביו\"ט", "הרי", "היא", "כרגלי", "הרועה"]

abbrev buyersLimit (boughtBeforeFestival : Bool) (deliveredOnFestival : Bool) : Bool := boughtBeforeFestival || !deliveredOnFestival
abbrev shepherdsLimit (handedToShepherd : Bool) (onFestival : Bool) : Bool := handedToShepherd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 4).take 3 = ["ר'", "דוסא", "אומר"]) else
  if p = «abba-shaul» then decide ((words.drop 9).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 23).take 4 = ["הרי", "היא", "כרגלי", "הלוקח"]) ∧
    (buyersLimit true d = true ∧ buyersLimit false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 36).take 4 = ["הרי", "היא", "כרגלי", "הרועה"]) ∧
    (shepherdsLimit true f = true ∧ shepherdsLimit false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LikeTheFeetOfTheBuyer
