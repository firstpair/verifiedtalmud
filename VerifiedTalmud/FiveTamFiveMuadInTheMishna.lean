import VerifiedTalmud.Catalog
/-! 1:4:1. The first flag marks damage by the tooth and the second that the animal ate food fit for it. The tooth is forewarned only for eating what is fit for it. The mishna counts five innocuous and five forewarned categories; the definition adds the two counts. -/
namespace Talmud.FiveTamFiveMuadInTheMishna
open Catalog

def words : List String := ["משנה:", "חֲמִשָּׁה", "תַמִּין", "וַחֲמִשָּׁה", "מוּעָדִין", "הַבְּהֵמָה", "אֵינָהּ", "מוּעֶדֶת", "לֹא", "לִיגַּח", "וְלֹא", "לִיגּוֹף", "וְלֹא", "לִישּׁוֹךְ", "וְלֹא", "לִרְבּוֹץ", "וְלֹא", "לִבְעוֹט.", "הַשֵּׁן", "מוּעֶדֶת", "לוֹכַל", "אֶת", "הָרָאוּי", "לָהּ.", "שׁוֹר", "הַמּוּעָד", "וְשׁוֹר", "הַמַּזִּיק", "בִּרְשׁוּת", "הַנִּיזּוֹק", "וְהָאָדָם."]

abbrev forewarnedTooth (tooth fitFood : Bool) := tooth && fitFood
abbrev categories (innocuous forewarned : Nat) : Nat := innocuous + forewarned

theorem textualCase (t f : Bool) :
    ((words.drop 18).take 5 = ["הַשֵּׁן", "מוּעֶדֶת", "לוֹכַל", "אֶת", "הָרָאוּי"]) ∧
    (forewarnedTooth t f = true ↔ t = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 1).take 4 = ["חֲמִשָּׁה", "תַמִּין", "וַחֲמִשָּׁה", "מוּעָדִין"]) ∧
    (categories 5 5 = 10 ∧ categories a b = categories b a) := by
  refine ⟨by decide, ?_⟩
  unfold categories
  omega

end Talmud.FiveTamFiveMuadInTheMishna
