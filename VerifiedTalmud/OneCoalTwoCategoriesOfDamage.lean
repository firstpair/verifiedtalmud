import VerifiedTalmud.Catalog
/-! 1:1:5. Fix Rebbi’s single incident of stumbling over a coal in the public domain and distinguish the two consequences. Classify the breakage caused by stumbling separately from the burning of clothing. -/
namespace Talmud.OneCoalTwoCategoriesOfDamage
open Catalog

def words : List String := ["תּוֹלְדוֹת", "הַבּוֹר.", "כָּל", "פִּירְקָא", "תְלִיתָיָיא", "דְתַנִּינָן", "בִּנְזִיקִין.", "רִבִּי", "תַנֵּי.", "הִנִּיחַ", "גַּחֶלֶת", "בִּרְשׁוּת", "הָרַבִּים", "וּבָא", "אַחֵר", "וְנִתְקַל", "בָּהּ", "וּצְלוּחִיתוֹ", "בְיָדוֹ.", "נִשְׂרְפוּ", "כֵלָיו", "וְנִשְׁבְּרָה", "צְלוּחִיתוֹ", "חַיָיב", "עַל", "הַצְּלוּחִית", "מִשּׁוּם", "בּוֹר", "וְעַל", "הַכֵּלִים", "מִשּׁוּם", "אֵשׁ."]

inductive Harm where | flask | garments deriving DecidableEq
inductive Basis where | pit | fire deriving DecidableEq
abbrev basis : Harm → Basis | .flask => .pit | .garments => .fire

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 2 = ["רִבִּי", "תַנֵּי."]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 2 = ["רִבִּי", "תַנֵּי."] ∧
     (words.drop 19).take 4 = ["נִשְׂרְפוּ", "כֵלָיו", "וְנִשְׁבְּרָה", "צְלוּחִיתוֹ"]) ∧
    (basis .flask ≠ basis .garments) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Harm) :
    (inPassage «rabi» = true ∧
     (words.drop 23).take 9 = ["חַיָיב", "עַל", "הַצְּלוּחִית", "מִשּׁוּם", "בּוֹר", "וְעַל", "הַכֵּלִים", "מִשּׁוּם", "אֵשׁ."]) ∧
    ((basis h = .pit ↔ h = .flask) ∧ (basis h = .fire ↔ h = .garments)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OneCoalTwoCategoriesOfDamage
