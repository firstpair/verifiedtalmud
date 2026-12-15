import VerifiedTalmud.Catalog
/-! 8:1:5. Where there is no wine, the reader recites one benediction that contains the seven of the Sabbath evening prayer; the function counts the benedictions summarized in n such summaries. The Great Rebbi Yose reports that “over there” the reader goes before the Ark in a place without wine. The flag marks a place without wine; the custom applies only there. -/
namespace Talmud.OneBenedictionOfSevenWithoutWine
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בְּרִיבִי", "נְהִיגִין", "תַּמָּן", "בְּמָקוֹם", "שֶׁאֵין", "יַיִן", "שְׁלִיחַ", "צִיבּוּר", "עוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "וְאוֹמֵר", "בְּרָכָה", "אַחַת", "מֵעֵין", "שֶׁבַע", "וְחוֹתֵם", "בִּמְקַדֵּשׁ", "יִשְׂרָאֵל", "וְאֶת", "יוֹם", "הַשַּׁבָּת."]

abbrev summary (n : Nat) : Nat := 7 * n
abbrev reportsCustom (p : Person) (noWine : Bool) : Bool := decide (p = «the-great-rebbi-yose») && noWine

def inPassage (p : Person) : Bool :=
  if p = «the-great-rebbi-yose» then decide ((words.drop 1).take 3 = ["רִבִּי", "יוֹסֵי", "בְּרִיבִי"]) else
  false

theorem textualCase  :
    (inPassage «the-great-rebbi-yose» = true ∧
     (words.drop 14).take 5 = ["וְאוֹמֵר", "בְּרָכָה", "אַחַת", "מֵעֵין", "שֶׁבַע"]) ∧
    (summary 1 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «the-great-rebbi-yose» = true ∧
     (words.drop 9).take 5 = ["שְׁלִיחַ", "צִיבּוּר", "עוֹבֵר", "לִפְנֵי", "הַתֵּיבָה"]) ∧
    (reportsCustom «the-great-rebbi-yose» w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OneBenedictionOfSevenWithoutWine
