import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:3:18. The flags mark an appointment obtained for money and real learning. The exposition applies the verse about an idol overlaid with gold and silver. The closing words point to Rabbi Yitzḥak bar Lazar in the synagogue of Caesarea as the opposite case. -/
namespace Talmud.AppointedForSilver
open Catalog

def words : List String := ["תִּירְגֵּם", "יַעֲקֹב", "אִישׁ", "כְּפַר", "נָבוּרַיָּא.", "הוֹי", "אוֹמֵר", "לָעֵץ", "הָקִיצָה", "עוּרִי", "לָאֶבֶן", "דּוֹמֵם", "הוּא", "יוֹרֶה.", "יוֹדֵעַ", "הוּא", "יוֹרֶה.", "הִנֵּה", "הוּא", "תָּפוּשׂ", "זָהָב", "וָכֶסֶף.", "לֹא", "בְּכַסְפִּיָיא", "אִיתְמַנֵּי.", "וְכָל", "רוּחַ", "אֵין", "בְּקִרְבּוֹ.", "לֹא", "חֲכִים", "כְּלוּם.", "הוֹי", "אוֹמֵר", "בְּעִיתוֹן", "מַמְּנִיָיה.", "וַיי", "בְּהֵיכַל", "קָדְשׁוֹ.", "הָא", "רִבִּי", "יִצְחָק", "בַּר", "לָּעְזָר", "בִּכְנִישְׁתָּא", "מְדַרְתָּא", "דְּקַיְסָרִין."]

abbrev worthy (paid wise : Bool) := wise && !paid

def inPassage (p : Person) : Bool :=
  if p = «yaakov-of-kefar-nevoraya» then decide ((words.drop 1).take 3 = ["יַעֲקֹב", "אִישׁ", "כְּפַר"]) else
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 41).take 3 = ["יִצְחָק", "בַּר", "לָּעְזָר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «habakkuk» then decide ((words.drop 5).take 3 = ["הוֹי", "אוֹמֵר", "לָעֵץ"]) else
  false

theorem textualCase (p w : Bool) :
    (participant «habakkuk» = true) ∧
    ((inPassage «yaakov-of-kefar-nevoraya» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 22).take 2 = ["לֹא", "בְּכַסְפִּיָיא"] ∧
     (words.drop 29).take 2 = ["לֹא", "חֲכִים"]) ∧
    (worthy p w = false ↔ p = true ∨ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (p w : Bool) :
    (participant «habakkuk» = true) ∧
    ((inPassage «yaakov-of-kefar-nevoraya» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 39).take 6 = ["הָא", "רִבִּי", "יִצְחָק", "בַּר", "לָּעְזָר", "בִּכְנִישְׁתָּא"]) ∧
    (worthy p w = true ↔ p = false ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.AppointedForSilver
