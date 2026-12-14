import VerifiedTalmud.Catalog
/-! 39b:13. Food already baked or already boiled; the first flag marks baking. The baraita means dough baked first and then boiled; the first flag marks prior baking, which excludes leavening in the pot. -/
namespace Talmud.BakedThenBoiledDoesNotLeaven
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "אלו", "דברים", "שאין", "באין", "לידי", "חימוץ", "האפוי", "והמבושל", "וחלוט", "שחלטו", "ברותחין", "מבושל", "אדמבשל", "ליה", "מחמע", "אמר", "רב", "פפא", "האפוי", "שבישלו", "קאמר"]

abbrev noLeaven (baked boiled : Bool) := baked || boiled
abbrev leavensInPot (bakedFirst boiledRaw : Bool) := boiledRaw && !bakedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 18).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 8 = ["אלו", "דברים", "שאין", "באין", "לידי", "חימוץ", "האפוי", "והמבושל"]) ∧
    (noLeaven true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 21).take 3 = ["האפוי", "שבישלו", "קאמר"]) ∧
    (leavensInPot true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BakedThenBoiledDoesNotLeaven
