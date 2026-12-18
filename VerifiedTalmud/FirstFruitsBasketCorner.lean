import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:4:6–7. The first flag marks baskets that stayed where they were set down, the second that the owner took them up again. Rav Mattania says they count as deposited if they stayed in place. The first flag marks a place “before the Eternal” (the west), the second a place “at the face of the altar” (the south). Only the south-west corner satisfies both verses. -/
namespace Talmud.FirstFruitsBasketCorner
open Catalog

def paragraph6 : List String := ["הוּנָא", "בָּעֵי.", "הֲנָחָה", "מַהוּ", "שֶׁתַּתִּיר", "לִמְחוּסְּרֵי", "זְמָן.", "אָמַר", "רַב", "מַּתַּנְיָיה", "הָדָא", "דְּתֵימַר", "בְּשֶׁחָזַר", "וּנְטָלָן.", "אֲבָל", "אִם", "הָיוּ", "בִּמְקוֹמָן", "כֶּהִנִּיחָן", "הֵן.", "רִבִּי", "יוֹנָה", "בָּעֵי.", "הִנִּיחָן", "בַּלַּיְלָה."]
def paragraph7 : List String := ["מַנִּיחָן", "בְּקֶרֶן", "דְּרוֹמִית", "מַעֲרָבִית.", "לִפְנֵי", "יי.", "יָכוֹל", "בְּמַעֲרָב.", "תַּלְמוּד", "לוֹמַר", "אֶל", "פְּנֵי", "הַמִּזְבֵּחַ.", "אִי", "לִפְנֵי", "הַמִּזְבֵּחַ", "יָכוֹל", "בְּדָרוֹם.", "תַּלְמוּד", "לוֹמַר", "לִפְנֵי", "יי.", "הָא", "כֵּיצַד.", "מַגִּישָׁן", "עַל", "קֶרֶן", "דְּרוֹמִית", "מַעֲרָבִית", "וּמַנִּיחָהּ", "בִּדְרוֹמָה", "שֶׁלְקֶרֶן."]

def words : List String := paragraph6 ++ paragraph7
abbrev deposited (stayed retaken : Bool) := stayed && !retaken
abbrev satisfies (west south : Bool) := west && south

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 20).take 3 = ["רִבִּי", "יוֹנָה", "בָּעֵי."]) else
  false


def participant (p : Person) : Bool :=
  if p = «huna-depositing-first-fruits» then decide ((paragraph6.drop 0).take 2 = ["הוּנָא", "בָּעֵי."]) else
  if p = «rebbi-mattaniah» then decide ((paragraph6.drop 8).take 2 = ["רַב", "מַּתַּנְיָיה"]) else
  false

theorem textualCase (s : Bool) :
    (participant «huna-depositing-first-fruits» = true ∧
     participant «rebbi-mattaniah» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     (words.drop 14).take 6 = ["אֲבָל", "אִם", "הָיוּ", "בִּמְקוֹמָן", "כֶּהִנִּיחָן", "הֵן."]) ∧
    (deposited true false = true ∧ deposited s true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 49).take 8 = ["מַגִּישָׁן", "עַל", "קֶרֶן", "דְּרוֹמִית", "מַעֲרָבִית", "וּמַנִּיחָהּ", "בִּדְרוֹמָה", "שֶׁלְקֶרֶן."]) ∧
    (satisfies true true = true ∧ satisfies w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FirstFruitsBasketCorner
