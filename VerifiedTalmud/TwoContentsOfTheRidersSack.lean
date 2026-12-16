import VerifiedTalmud.Catalog
/-! 3:5:15. The first trigger is a sack full of scrolls. The second is the presence of human remains. Either supplies a listed case, without transferring the fullness condition to the second. Compare the two triggers separately. Carrying behind and riding together implement the arrangement described for each. -/
namespace Talmud.TwoContentsOfTheRidersSack
open Catalog

def words : List String := ["דִּייסַקִּי", "שֶׁהִיא", "מְלֵיאָה", "סְפָרִים", "אוֹ", "שֶׁהָיוּ", "בְתוֹכָהּ", "עַצְמוֹת", "הַמֵּת", "הֲרֵי", "זֶה", "מִפְשִׁילָן", "מֵאֲחוֹרָיו", "וְרוֹכֵב."]

abbrev listed1016 (fullScrolls bones : Bool) := fullScrolls || bones
abbrev follows1016 (fullScrolls bones behind rides : Bool) := listed1016 fullScrolls bones → behind = true ∧ rides = true

theorem textualCase (s : Bool) :
    ((words.drop 0).take 9 = ["דִּייסַקִּי", "שֶׁהִיא", "מְלֵיאָה", "סְפָרִים", "אוֹ", "שֶׁהָיוּ", "בְתוֹכָהּ", "עַצְמוֹת", "הַמֵּת"]) ∧
    (listed1016 s true = true ∧ listed1016 s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b r : Bool) :
    ((words.drop 9).take 5 = ["הֲרֵי", "זֶה", "מִפְשִׁילָן", "מֵאֲחוֹרָיו", "וְרוֹכֵב."]) ∧
    ((follows1016 true false b r ↔ follows1016 false true b r) ∧ (follows1016 false true b r ↔ b = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.TwoContentsOfTheRidersSack
