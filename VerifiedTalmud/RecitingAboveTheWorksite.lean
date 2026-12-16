import VerifiedTalmud.Catalog
/-! 2:5:1–2. Prayer is excluded for both occupations at either elevated site. The gloss pairs hourly workers with the tree and professionals with the wall. Unlisted pairings are outside this description. -/
namespace Talmud.RecitingAboveTheWorksite
open Catalog

def paragraph1 : List String := ["משנה:", "הָאוּמָנִין", "קוֹרִין", "בְּרֹאשׁ", "הָאִילָן", "אוֹ", "בְרֹאשׁ", "הַנִּדְבָּךְ", "מַה", "שֶׁאֵין", "רְשָאִין", "לַעֲשׂוֹת", "כֵּן", "בִּתְפִילָּה."]
def paragraph2 : List String := ["הלכה:", "[כֵּינִי]", "מַתְנִיתָה", "הַפּוֹעֲלִין", "קוֹרִין", "בְּרֹאשׁ", "הָאִילָן", "וְהָאוּמָנִין", "בְּרֹאשׁ", "הַנִּדְבָּךְ."]

def words : List String := paragraph1 ++ paragraph2
abbrev described360 (prayer professional wall : Bool) := !prayer && (professional == wall)

theorem textualCase (p w : Bool) :
    ((words.drop 8).take 6 = ["מַה", "שֶׁאֵין", "רְשָאִין", "לַעֲשׂוֹת", "כֵּן", "בִּתְפִילָּה."]) ∧
    (described360 true p w = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (p w : Bool) :
    ((words.drop 17).take 7 = ["הַפּוֹעֲלִין", "קוֹרִין", "בְּרֹאשׁ", "הָאִילָן", "וְהָאוּמָנִין", "בְּרֹאשׁ", "הַנִּדְבָּךְ."]) ∧
    (described360 false p w = true ↔ p = w) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.RecitingAboveTheWorksite
