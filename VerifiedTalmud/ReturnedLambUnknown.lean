import VerifiedTalmud.Catalog
/-! 10:8:1. Liable. The flag says whether owners knew. -/
namespace Talmud.ReturnedLambUnknown
open Catalog

def words : List String := ["משנה:", "הַגּוֹנֵב", "טָלֶה", "מִן", "הָעֵדֶר", "וְהֶחֱזִירוֹ", "וָמֵת", "אוֹ", "נִגְנַב", "חַיָיב", "בְּאַחֵרָיוּתוֹ.", "לֹא", "יָדְעוּ", "הַבְּעָלִים", "לֹא", "בִגְנֵיבָתוֹ", "וְלֹא", "בַחֲזִירָתוֹ", "וּמָנוּ", "אֶת", "הַצֹּאן", "וּשְׁלֵימָה", "הִיא", "פָּטוּר", "מִלְּשַׁלֵּם."]

abbrev liable5704 (known : Bool) : Bool := known

theorem textualCase  :
    ((words.drop 1).take 10 = ["הַגּוֹנֵב", "טָלֶה", "מִן", "הָעֵדֶר", "וְהֶחֱזִירוֹ", "וָמֵת", "אוֹ", "נִגְנַב", "חַיָיב", "בְּאַחֵרָיוּתוֹ."]) ∧
    (liable5704 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["וּמָנוּ", "אֶת", "הַצֹּאן", "וּשְׁלֵימָה", "הִיא", "פָּטוּר", "מִלְּשַׁלֵּם."]) ∧
    (liable5704 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnedLambUnknown
