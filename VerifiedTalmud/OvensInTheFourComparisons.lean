import VerifiedTalmud.Catalog
/-! 29a:1–2. The end of summer is paired with a heated oven and winter fever with a cold one. Extract the words following each mnemonic marker. The first comparison uses the smell of meat and the last an image of clay. Count the two mnemonic pairs in each paragraph. -/
namespace Talmud.OvensInTheFourComparisons
open Catalog

def paragraph1 : List String := ["הרהורי", "עבירה", "קשו", "מעבירה", "וסימניך", "ריחא", "דבישרא", "שילהי", "דקייטא", "קשיא", "מקייטא", "וסימניך", "תנורא", "שגירא"]
def paragraph2 : List String := ["אישתא", "דסיתוא", "קשיא", "מדקייטא", "וסימניך", "תנורא", "קרירא", "מיגמר", "בעתיקתא", "קשיא", "מחדתא", "וסימניך", "טינא", "בר", "טינא"]

def words : List String := paragraph1 ++ paragraph2
abbrev images69 (p : List String) := ((p.splitOn "וסימניך").drop 1).map (fun xs => xs.take 2)

theorem textualCase  :
    ((words.drop 7).take 7 = ["שילהי", "דקייטא", "קשיא", "מקייטא", "וסימניך", "תנורא", "שגירא"] ∧
     (words.drop 14).take 7 = ["אישתא", "דסיתוא", "קשיא", "מדקייטא", "וסימניך", "תנורא", "קרירא"]) ∧
    ((images69 paragraph1).getLast? = some ["תנורא","שגירא"] ∧ (images69 paragraph2).head? = some ["תנורא","קרירא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["וסימניך", "ריחא", "דבישרא"] ∧
     (words.drop 25).take 4 = ["וסימניך", "טינא", "בר", "טינא"]) ∧
    ((images69 paragraph1).length = 2 ∧ (images69 paragraph2).length = 2 ∧ (images69 paragraph1).head? = some ["ריחא","דבישרא"] ∧ paragraph2.reverse.take 3 = ["טינא","בר","טינא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OvensInTheFourComparisons
