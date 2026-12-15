import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19:2:5. Yoḥanan bar Marius distinguishes the lower and upper positions. True marks an already reported action. False records a proposal awaiting a ruling. It does not signify a prohibition. -/
namespace Talmud.TheTwoLevelsInMariusQuestion
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בַּר", "מַרָיָיה", "בָעֵי.", "נִתְעָרְבוּ", "מִלְּמַטָּן", "מָהוּ", "לַחֲזוֹר", "וְלַעֲרוֹת", "עֲלֵיהֶן", "מִלְּמַעֲלָן."]

inductive Level where | bottom | top deriving DecidableEq
abbrev acts := [(Level.bottom,true),(Level.top,false)]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-johanan-b-marius» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוֹחָנָן", "בַּר", "מַרָיָיה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-johanan-b-marius» = true ∧
     (words.drop 5).take 2 = ["נִתְעָרְבוּ", "מִלְּמַטָּן"] ∧
     (words.drop 8).take 4 = ["לַחֲזוֹר", "וְלַעֲרוֹת", "עֲלֵיהֶן", "מִלְּמַעֲלָן."]) ∧
    (acts.map Prod.fst = [.bottom,.top] ∧ acts.map Prod.snd = [true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-johanan-b-marius» = true ∧
     (words.drop 7).take 5 = ["מָהוּ", "לַחֲזוֹר", "וְלַעֲרוֹת", "עֲלֵיהֶן", "מִלְּמַעֲלָן."]) ∧
    (acts.filter (fun a => !a.2) = [(.top,false)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoLevelsInMariusQuestion
