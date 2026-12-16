import VerifiedTalmud.Catalog
/-! 9:3:1. Classify only the nine listed events. The first three call for the original valuation. The later list allows tender of the object itself. The two coin cases isolate the contrast between a physical split and withdrawal from circulation. -/
namespace Talmud.TwoChangesToAStolenCoin
open Catalog

def words : List String := ["משנה:", "גָּזַל", "מַטְבֵּעַ", "וְנִסְדַּק", "פֵּירוֹת", "וְהִרְכִּיבוּ", "יַיִן", "וְהֶחֱמִיץ", "מְשַׁלֵּם", "כְּשָׁעַת", "הַגְּזֵילָה.", "מַטְבֵּעַ", "וְנִפְסַל", "תְּרוּמָה", "וְנִטְמֵאת", "חָמֵץ", "וְעָבַר", "עָלָיו", "הַפֶּסַח", "בְּהֵמָה", "וְנֶעֶבְדָה", "בָהּ", "עֲבֵירֵה", "אוֹ", "שֶׁנִּפְסְלָה", "מֵעַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "אוֹ", "שֶׁהָיְתָה", "יוֹצֵאת", "לִיסָּקֵל", "אוֹמֵר", "לוֹ", "הֲרֵי", "שֶׁלָּךְ", "לְפָנֶיךָ."]

inductive Change1005 where
  | cracked | rotten | soured | invalidated | impure | passedFestival | offense | disqualified | condemned
  deriving DecidableEq
open Change1005
def original1005 : Change1005 → Bool
  | cracked | rotten | soured => true
  | _ => false

theorem textualCase (e : Change1005) :
    ((words.drop 1).take 10 = ["גָּזַל", "מַטְבֵּעַ", "וְנִסְדַּק", "פֵּירוֹת", "וְהִרְכִּיבוּ", "יַיִן", "וְהֶחֱמִיץ", "מְשַׁלֵּם", "כְּשָׁעַת", "הַגְּזֵילָה."]) ∧
    (original1005 e = true ↔ e = cracked ∨ e = rotten ∨ e = soured) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 11).take 2 = ["מַטְבֵּעַ", "וְנִפְסַל"] ∧
     (words.drop 32).take 5 = ["אוֹמֵר", "לוֹ", "הֲרֵי", "שֶׁלָּךְ", "לְפָנֶיךָ."]) ∧
    (original1005 cracked = true ∧ original1005 invalidated = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoChangesToAStolenCoin
