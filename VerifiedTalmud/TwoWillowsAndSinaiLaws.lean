import VerifiedTalmud.Catalog
/-! 34a:1–2. The count is of willow mitzvot derived from the verse. Abba Shaul reads the plural as two: one for the lulav and one for the Temple; the Rabbis read one from the verse. Rabbi Assi (the catalog’s rabbi-assi entry) in the name of Rabbi Yoḥanan: the ten saplings, the willow and the water libation are three laws given to Moses at Sinai. -/
namespace Talmud.TwoWillowsAndSinaiLaws
open Catalog

def paragraph1 : List String := ["אבא", "שאול", "אומר", "ערבי", "שתים", "אחת", "ללולב", "ואחת", "למקדש"]
def paragraph2 : List String := ["ורבנן", "למקדש", "מנא", "להו", "הלכתא", "גמירי", "להו", "דא\"ר", "אסי", "א\"ר", "יוחנן", "עשר", "נטיעות", "ערבה", "וניסוך", "המים", "הלכה", "למשה", "מסיני"]

def words : List String := paragraph1 ++ paragraph2
abbrev willowMitzvot (abbaShaul : Bool) : Nat := if abbaShaul then 2 else 1
abbrev sinaiLaws : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 0).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-assi» then decide ((words.drop 17).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["אבא", "שאול", "אומר", "ערבי", "שתים", "אחת", "ללולב", "ואחת", "למקדש"]) ∧
    (willowMitzvot true = 2 ∧ willowMitzvot false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 8 = ["עשר", "נטיעות", "ערבה", "וניסוך", "המים", "הלכה", "למשה", "מסיני"]) ∧
    (sinaiLaws = 3 ∧ willowMitzvot false + 1 = willowMitzvot true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWillowsAndSinaiLaws
