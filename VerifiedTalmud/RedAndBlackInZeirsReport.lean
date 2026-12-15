import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7:4:3. Ze’ir bar Ḥinena reports Ḥanina’s qualification for the red ones. The earlier rule is left abstract and the teacher’s patronymic is absent. Within the two colors in the report, the black ones are separated. -/
namespace Talmud.RedAndBlackInZeirsReport
open Catalog

def words : List String := ["זְעִיר", "בַּר", "חִינְנָא", "בְשֵׁם", "רִבִּי", "חֲנִינָא.", "הָדָא", "דָאַתְּ", "אָמַר.", "בָּאֲדוּמוֹת.", "אֲבָל", "בִּשְׁחוֹרוֹת", "פּוֹרְשׁוֹת", "הֵן."]

inductive Treatment where | priorRule | separate deriving DecidableEq
abbrev treatment (red : Bool) := if red then Treatment.priorRule else Treatment.separate

def inPassage (p : Person) : Bool :=
  if p = «zeira-b-hinena» then decide ((words.drop 0).take 3 = ["זְעִיר", "בַּר", "חִינְנָא"]) else
  false

theorem textualCase  :
    (inPassage «zeira-b-hinena» = true ∧
     (words.drop 0).take 6 = ["זְעִיר", "בַּר", "חִינְנָא", "בְשֵׁם", "רִבִּי", "חֲנִינָא."] ∧
     (words.drop 6).take 4 = ["הָדָא", "דָאַתְּ", "אָמַר.", "בָּאֲדוּמוֹת."]) ∧
    (treatment true = .priorRule) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «zeira-b-hinena» = true ∧
     (words.drop 10).take 4 = ["אֲבָל", "בִּשְׁחוֹרוֹת", "פּוֹרְשׁוֹת", "הֵן."]) ∧
    (treatment r = .separate ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedAndBlackInZeirsReport
