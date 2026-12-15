import VerifiedTalmud.Catalog
/-! 119a:8. The first flag marks a sharecropper who weighs and takes his own share himself, the second honesty. He weighed and gave, and weighed and took; Rav Ḥisda dismissed him. “The wealth of the sinner is laid up for the righteous”: a dishonest sharecropper is not kept on, whatever he does. -/
namespace Talmud.HisdaDismissedTheSharecropper
open Catalog

def words : List String := ["רב", "חסדא", "הוה", "ליה", "ההוא", "אריסא", "דהוה", "תקיל", "ויהיב", "תקיל", "ושקיל", "סלקיה", "קרא", "אנפשיה", "(משלי", "יג,", "כב)", "וצפון", "לצדיק", "חיל", "חוטא"]

abbrev keptOn (weighsOwnShare honest : Bool) : Bool := honest && !weighsOwnShare

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 5 = ["דהוה", "תקיל", "ויהיב", "תקיל", "ושקיל"]) ∧
    (keptOn true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 17).take 4 = ["וצפון", "לצדיק", "חיל", "חוטא"]) ∧
    (keptOn w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HisdaDismissedTheSharecropper
