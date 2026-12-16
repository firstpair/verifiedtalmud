import VerifiedTalmud.Catalog
/-! 5:3:1. The model lists the two materials explicitly mentioned without excluding other historical practices. Index Jerusalem courtyards by natural numbers, allowing repetitions. Derive the universal reading of the narrative claim without estimating brightness. -/
namespace Talmud.LightInEveryCourtyard
open Catalog

def words : List String := ["משנה:", "מִבְּלָאֵי", "מִכְנְסֵי", "כֹהֲנִים", "וּמֵהֶמְיָינֵיהֶן", "הָיוּ", "מַפְקִיעִין", "וּבָהֶן", "הָיוּ", "מַדְלִיקִין", "לֹא", "הָיְתָה", "חָצֵר", "בִּירוּשָׁלִַם", "שֶׁלֹּא", "הָיְתָה", "מְאִירָה", "מֵאוֹר", "בֵּית", "הַשּׁוֹאֵבָה:"]

inductive Garment1218 where
  | trousers | belt
  deriving DecidableEq
open Garment1218
abbrev wickSources1218 := [trousers,belt]
abbrev report1218 (lit : Nat → Prop) := ¬ ∃ court, ¬ lit court

theorem textualCase (g : Garment1218) :
    ((words.drop 1).take 9 = ["מִבְּלָאֵי", "מִכְנְסֵי", "כֹהֲנִים", "וּמֵהֶמְיָינֵיהֶן", "הָיוּ", "מַפְקִיעִין", "וּבָהֶן", "הָיוּ", "מַדְלִיקִין"]) ∧
    (g ∈ wickSources1218 ∧ wickSources1218.length = 2) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (lit : Nat → Prop) :
    ((words.drop 10).take 10 = ["לֹא", "הָיְתָה", "חָצֵר", "בִּירוּשָׁלִַם", "שֶׁלֹּא", "הָיְתָה", "מְאִירָה", "מֵאוֹר", "בֵּית", "הַשּׁוֹאֵבָה:"]) ∧
    (report1218 lit → ∀ c, lit c) := by
  refine ⟨by decide, ?_⟩
  intro h c
  apply Classical.byContradiction
  intro hn
  exact h ⟨c, hn⟩

end Talmud.LightInEveryCourtyard
