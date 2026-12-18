import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OfferingAndVow
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 4:6:8.
MODELING: Take the temporal order in Yose's proposed scriptural reason strictly. Compare only with reversing that order without attributing a specific converse to Yehuda. -/

def criterion (p : Person) (offering : Nat) (vow : Nat) := p=«rabbi-yose-b-chalafta» ∧ offering<vow

def reverseRule (offering : Nat) (vow : Nat) := vow<offering

def attribution8 : List String := ["מַאי", "טַעֲמָא", "דְּרִבִּי", "יוֹסֵי.", "קָרְבָּנוֹ", "לַיי", "עַל", "נִזְרוֹ.", "שֶׁיִּקְדּוֹם", "קָרְבָּנוֹ", "לְנִזְרוֹ.", "וְלֹא", "שֶׁיִּקְדּוֹם", "נִזְרוֹ", "לְקָרְבָּנוֹ.", "הֲווֹן", "בְּעֵיי", "מֵימַר.", "רִבִּי", "יְהוּדָה", "יוֹדֵי", "לְרִבִּי", "יוֹסֵי.", "אַשְׁכְּחֵיה", "אֲמַר.", "לֹא", "דוֹ", "מוֹדוּ", "לְדוֹ", "וְלֹא", "דוֹ", "מוֹדוּ", "לְדוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution8.drop 18).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem unsettledTie (offering : Nat) (vow : Nat) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬criterion «rabbi-yose-b-chalafta» offering vow ∧ ¬reverseRule offering vow ↔ offering=vow) := by
  refine ⟨by decide, ?_⟩
  unfold criterion reverseRule at *
  grind

theorem preservingPriority (offering : Nat) (vow : Nat) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (criterion «rabbi-yose-b-chalafta» offering vow → ∀ n : Nat, (criterion «rabbi-yose-b-chalafta» offering (vow-n) ↔ n<vow-offering)) := by
  refine ⟨by decide, ?_⟩
  unfold criterion at *
  grind

end Talmud.OfferingAndVow
