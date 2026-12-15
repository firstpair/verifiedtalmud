import VerifiedTalmud.Catalog
/-! 114a:4. Rabbi Ḥiyya bar Abba in Rabbi Yoḥanan’s name: Isaiah was clothed, but in tattered garments, which the verse calls naked. The first flag marks wearing clothes, the second that they were tattered. Likewise barefoot means walking in patched shoes. The first flag marks wearing shoes, the second that they were patched. -/
namespace Talmud.IsaiahNakedInTatters
open Catalog

def words : List String := ["ואמר", "רבי", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "מאי", "דכתיב", "(ישעיהו", "כ,", "ג)", "כאשר", "הלך", "עבדי", "ישעיהו", "ערום", "ויחף", "ערום", "בבגדים", "בלואים", "ויחף", "במנעלים", "המטולאים"]

abbrev calledNaked (clothed tattered : Bool) : Bool := !clothed || tattered
abbrev calledBarefoot (shod patched : Bool) : Bool := !shod || patched

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «isaiah» then decide ((words.drop 16).take 1 = ["ישעיהו"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 19).take 3 = ["ערום", "בבגדים", "בלואים"]) ∧
    (calledNaked true true = true ∧ calledNaked true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 22).take 3 = ["ויחף", "במנעלים", "המטולאים"]) ∧
    (calledBarefoot true true = true ∧ calledBarefoot true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IsaiahNakedInTatters
