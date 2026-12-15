import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9:5:4. Tanḥuma ben Yehudah repeats the same two words of praise. His patronymic differs from the catalog’s Tanḥuma bar Abba. The list assigns praise to both judgment and mercy, retaining their distinction. -/
namespace Talmud.PraiseUnderBothMeasures
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "תַּנְחוּמָא", "בֶּן", "יְהוּדָה", "בֵּאלֹהִים", "אֲהַלֵּל", "דָּבָר", "בַּיי", "אֲהַלֵּל", "דָּבָר.", "בֵּין", "עַל", "מִדַּת", "הַדִּין", "בֵּין", "עַל", "מִדַּת", "רַחֲמִים", "אֲהַלֵּל", "דָּבָר."]

inductive Measure where | judgment | mercy deriving DecidableEq
abbrev praise := [Measure.judgment,.mercy]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tanhuma-b-yehudah» then decide ((words.drop 1).take 4 = ["רִבִּי", "תַּנְחוּמָא", "בֶּן", "יְהוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-tanhuma-b-yehudah» = true ∧
     (words.drop 5).take 6 = ["בֵּאלֹהִים", "אֲהַלֵּל", "דָּבָר", "בַּיי", "אֲהַלֵּל", "דָּבָר."]) ∧
    ((words.drop 6).take 1 = (words.drop 9).take 1 ∧ words[7]?.map (fun s => s ++ ".") = words[10]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-tanhuma-b-yehudah» = true ∧
     (words.drop 11).take 10 = ["בֵּין", "עַל", "מִדַּת", "הַדִּין", "בֵּין", "עַל", "מִדַּת", "רַחֲמִים", "אֲהַלֵּל", "דָּבָר."]) ∧
    (Measure.judgment ∈ praise ∧ Measure.mercy ∈ praise ∧ praise.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PraiseUnderBothMeasures
