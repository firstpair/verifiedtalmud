import VerifiedTalmud.Catalog
/-! 1:1:10. The first flag marks the second Adar. The second flag says whether the added designation is required. Rabbi Yuda says that writing the second Adar is enough. Exactly which wording he accepts is not modeled. -/
namespace Talmud.SecondAdarInDeeds
open Catalog

def words : List String := ["אֲבָל", "לְעִנְיָין", "שְׁטָרוֹת", "כּוֹתְבִין", "אֲדָר", "הָרִאשׁוֹן", "וַאֲדָר", "הַשֵּׁינִי.", "אֶלָּא", "שֶׁכּוֹתְבִין", "אֲדָר", "הַשֵּׁינִי", "תִינְיָין.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "אֲדָר", "הַשֵּׁינִי", "כוֹתֵב", "וְדַיּוֹ."]

abbrev extraWord (second required : Bool) := second && required

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 1 = ["יוּדָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["אֶלָּא", "שֶׁכּוֹתְבִין", "אֲדָר", "הַשֵּׁינִי", "תִינְיָין."]) ∧
    (extraWord s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 4 = ["אֲדָר", "הַשֵּׁינִי", "כוֹתֵב", "וְדַיּוֹ."]) ∧
    (extraWord s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondAdarInDeeds
