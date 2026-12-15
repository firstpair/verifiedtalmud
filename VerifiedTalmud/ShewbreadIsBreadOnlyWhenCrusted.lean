import VerifiedTalmud.Catalog
/-! 1:10:4. The first flag marks shewbread, the second that it has crusted in the oven. The Sage is left unnamed: the Hebrew רבי לעזר does not settle Eliezer or Elazar. Its surface must form a crust; then it is bread. -/
namespace Talmud.ShewbreadIsBreadOnlyWhenCrusted
open Catalog

def words : List String := ["מוֹדֶה", "רִבִּי", "לִעֶזֶר", "בְּלֶחֶם", "הַפָּנִים", "שֶׁאֵינָהּ", "קְרוּיָיה", "לֶחֶם", "עַד", "שֶׁיִּקְרְמוּ", "פָנֶיהָ", "בַתַּנּוּר."]

abbrev isBread (shewbread crusted : Bool) : Bool := !shewbread || crusted

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["מוֹדֶה", "רִבִּי", "לִעֶזֶר", "בְּלֶחֶם", "הַפָּנִים"]) ∧
    (isBread true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 8).take 3 = ["עַד", "שֶׁיִּקְרְמוּ", "פָנֶיהָ"]) ∧
    (isBread true true = true ∧ isBread true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShewbreadIsBreadOnlyWhenCrusted
