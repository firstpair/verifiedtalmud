import VerifiedTalmud.Catalog
/-! 7:1:15. Restrict attention to the surviving brother in the proposed case. Assume the other conditions for the bond and vary only prior betrothal, death and surviving children. The question concerns the relationship at the brother’s death. The later assault plays no role in determining that prior status. -/
namespace Talmud.TheBrothersWidowAndChildren
open Catalog

def words : List String := ["וְאֵשֶׁת", "אָחִיו", "לָאו", "יְבִימְתּוֹ", "הִיא.", "תִּיפְתָּר", "שֶׁמֵּת", "אָחִיו", "וְהָיוּ", "לוֹ", "בָנִים", "וְאֵירַשׂ", "אִשָּׁה", "וּמֵת", "וּבָא", "אָחִיו", "וְאָנְסָהּ."]

abbrev widow1835 (bond died : Bool) := bond && died
abbrev levirate1835 (bond died children : Bool) := widow1835 bond died && !children

theorem textualCase (b d c : Bool) :
    ((words.drop 0).take 5 = ["וְאֵשֶׁת", "אָחִיו", "לָאו", "יְבִימְתּוֹ", "הִיא."] ∧
     (words.drop 5).take 6 = ["תִּיפְתָּר", "שֶׁמֵּת", "אָחִיו", "וְהָיוּ", "לוֹ", "בָנִים"]) ∧
    ((widow1835 b d = true ∧ levirate1835 b d c = false) ↔ b = true ∧ d = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> cases c <;> decide

theorem consequence (b d : Bool) :
    ((words.drop 8).take 6 = ["וְהָיוּ", "לוֹ", "בָנִים", "וְאֵירַשׂ", "אִשָּׁה", "וּמֵת"]) ∧
    (levirate1835 b d false ≠ levirate1835 b d true ↔ b = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.TheBrothersWidowAndChildren
