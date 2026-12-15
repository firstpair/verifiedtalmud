import VerifiedTalmud.Catalog
/-! 77a:12. Isaiah is told to remove his shoe and then walks barefoot, so barefoot means without sandals. The first flag is that the shoe was removed; the second that he wore patched shoes. Just as naked there means in worn clothes, barefoot may mean in patched shoes; on that reading he was not unshod. -/
namespace Talmud.BarefootAndPatchedShoes
open Catalog

def words : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "מהכא", "(ישעיהו", "כ,", "ב)", "לך", "ופתחת", "השק", "מעל", "מתניך", "ונעלך", "תחלוץ", "מעל", "רגלך", "וכתיב", "(ישעיהו", "כ,", "ב)", "ויעש", "כן", "הלוך", "ערום", "ויחף", "יחף", "ממאי", "לאו", "מנעילת", "הסנדל", "ואימא", "במנעלים", "המטולאים", "דאי", "לא", "תימא", "הכי", "ערום", "ערום", "ממש", "אלא", "בבגדים", "בלויים", "הכא", "נמי", "במנעלים", "המטולאים"]

abbrev unshod (removed patched : Bool) : Bool := removed && !patched

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 15).take 4 = ["ונעלך", "תחלוץ", "מעל", "רגלך"]) ∧
    (unshod r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 46).take 4 = ["הכא", "נמי", "במנעלים", "המטולאים"]) ∧
    (unshod r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BarefootAndPatchedShoes
