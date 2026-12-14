import VerifiedTalmud.Catalog
/-! 87b:3. Rabbi Shimon requires the word “oath” for each item; the first flag marks his view, the second a repeated oath. He is taken as Rabbi Shimon bar Yoḥai. On the other view one oath over several items already yields separate liabilities, whatever repetition. -/
namespace Talmud.KonamOnFigsAndSeparateOaths
open Catalog

def words : List String := ["אמרה", "קונם", "תאנה", "אמר", "רבא", "מתני'", "רבי", "שמעון", "היא", "דאמר", "עד", "שיאמר", "שבועה", "לכל", "אחד", "ואחד"]

abbrev separateLiabilities (simeonView repeatedOath : Bool) := !simeonView || repeatedOath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 3 = ["שמעון", "היא", "דאמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 6 = ["עד", "שיאמר", "שבועה", "לכל", "אחד", "ואחד"]) ∧
    (separateLiabilities true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["רבי", "שמעון", "היא", "דאמר"]) ∧
    (separateLiabilities false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.KonamOnFigsAndSeparateOaths
