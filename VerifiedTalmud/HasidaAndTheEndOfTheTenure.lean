import VerifiedTalmud.Catalog
/-! 9:11:9. Moving the cutoff for the sound of the hammer from the beginning to the end of the tenure adds exactly the interval of that tenure. The beginning and end readings differ on some day in the proposed direction exactly when the tenure has positive length. Rabbi Ḥizkiya assents to the later boundary. -/
namespace Talmud.HasidaAndTheEndOfTheTenure
open Catalog

def words : List String := ["עַד", "יָמָיו", "הָיָה", "פַּטִּישׁ", "מַכֶּה", "בִירוּשָׁלֵם", "עַד", "תְּחִילַּת", "יָמָיו.", "רִבִּי", "חֲסִידָה", "שָׁאַל", "לְרִבִּי", "חִזְקִיָּה", "לֹא", "מִסְתַּבְּרָא", "עַד", "סוֹף", "יָמָיו.", "אָמַר", "לֵיהּ", "אַף", "אֲנָא", "סָבַר", "כֵּן."]

def before (boundary day : Nat) := day < boundary

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hasida» then decide ((words.drop 9).take 2 = ["רִבִּי", "חֲסִידָה"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 12).take 2 = ["לְרִבִּי", "חִזְקִיָּה"]) else
  false

theorem textualCase (s e d : Nat) :
    (inPassage «rebbi-hasida» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 6).take 3 = ["עַד", "תְּחִילַּת", "יָמָיו."] ∧
     (words.drop 14).take 5 = ["לֹא", "מִסְתַּבְּרָא", "עַד", "סוֹף", "יָמָיו."]) ∧
    ((before e d ∧ ¬ before s d) ↔ s ≤ d ∧ d < e) := by
  refine ⟨by decide, ?_⟩
  unfold before
  omega

theorem consequence (s e : Nat) :
    (inPassage «rebbi-hasida» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 9).take 10 = ["רִבִּי", "חֲסִידָה", "שָׁאַל", "לְרִבִּי", "חִזְקִיָּה", "לֹא", "מִסְתַּבְּרָא", "עַד", "סוֹף", "יָמָיו."] ∧
     (words.drop 21).take 4 = ["אַף", "אֲנָא", "סָבַר", "כֵּן."]) ∧
    ((∃ d, before e d ∧ ¬ before s d) ↔ s < e) := by
  refine ⟨by decide, ?_⟩
  unfold before
  constructor
  · rintro ⟨d,h,k⟩; omega
  · intro h; exact ⟨s,h,by omega⟩

end Talmud.HasidaAndTheEndOfTheTenure
