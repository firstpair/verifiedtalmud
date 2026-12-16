import VerifiedTalmud.Catalog
/-! 4:4:2. The repetition of ox gives each of the three owner descriptions its own case. The list has no duplicate description. The opening quotes the contrasting owner from the mishna. Of the four descriptions only that opening case lies outside the expanded list. -/
namespace Talmud.TheRepeatedOxInTheClarification
open Catalog

def words : List String := ["הלכה:", "שׁוֹר", "שֶׁלְּפִיקֵּחַ", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "שׁוֹר", "שֶׁלְּחֵרֵשׁ", "שׁוֹר", "שֶׁלְּשׁוֹטֶה", "שׁוֹר", "שֶׁלְּקָטָן."]

inductive Owner1003 where
  | competent | deafMute | unsound | minor
  deriving DecidableEq
open Owner1003
def listed1003 := [deafMute, unsound, minor]

theorem textualCase  :
    ((words.drop 4).take 8 = ["כֵּינִי", "מַתְנִיתָא.", "שׁוֹר", "שֶׁלְּחֵרֵשׁ", "שׁוֹר", "שֶׁלְּשׁוֹטֶה", "שׁוֹר", "שֶׁלְּקָטָן."]) ∧
    (listed1003.length = 3 ∧ listed1003.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Owner1003) :
    ((words.drop 1).take 3 = ["שׁוֹר", "שֶׁלְּפִיקֵּחַ", "כול׳."] ∧
     (words.drop 6).take 6 = ["שׁוֹר", "שֶׁלְּחֵרֵשׁ", "שׁוֹר", "שֶׁלְּשׁוֹטֶה", "שׁוֹר", "שֶׁלְּקָטָן."]) ∧
    (o ∈ listed1003 ↔ o ≠ competent) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheRepeatedOxInTheClarification
