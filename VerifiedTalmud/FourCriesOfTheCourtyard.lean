import VerifiedTalmud.Catalog
/-! 28a:31–32. The first cry is against Ḥofni and Pineḥas, the sons of Eli, who defiled the Sanctuary; each cry counts once. Yoḥanan ben Nedavai, the student of Pinkai, is the subject of the second cry; neither has a catalog entry. -/
namespace Talmud.FourCriesOfTheCourtyard
open Catalog

def paragraph31 : List String := ["גמ׳", "ת\"ר", "ד'", "צווחות", "צווחה", "עזרה", "צווחה", "אחת", "הוציאו", "מיכן", "בני", "עלי", "חפני", "ופנחס", "שטימאו", "את", "ההיכל"]
def paragraph32 : List String := ["צווחה", "שניה", "פתחו", "שערים", "ויכנס", "יוחנן", "בן", "נדבאי", "תלמידו", "של", "פינקאי", "וימלא", "כרסו", "מקדשי", "שמים", "אמרו", "על", "בן", "נדבאי", "שהיה", "אוכל", "ארבע", "סאה", "גוזלות"]

def words : List String := paragraph31 ++ paragraph32
abbrev cries (a b c d : Nat) : Nat := a + b + c + d
abbrev glutton (seahs : Nat) : Bool := decide (seahs ≥ 4)

def inPassage (p : Person) : Bool :=
  if p = «eli» then decide ((words.drop 10).take 2 = ["בני", "עלי"]) else
  if p = «hofni» then decide ((words.drop 11).take 3 = ["עלי", "חפני", "ופנחס"]) else
  if p = «pinchas-(son-of-eli)» then decide ((words.drop 12).take 3 = ["חפני", "ופנחס", "שטימאו"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «eli» = true ∧
     inPassage «hofni» = true ∧
     inPassage «pinchas-(son-of-eli)» = true ∧
     (words.drop 2).take 10 = ["ד'", "צווחות", "צווחה", "עזרה", "צווחה", "אחת", "הוציאו", "מיכן", "בני", "עלי"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → cries a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold cries
  omega

theorem consequence  :
    (inPassage «eli» = true ∧
     inPassage «hofni» = true ∧
     inPassage «pinchas-(son-of-eli)» = true ∧
     (words.drop 36).take 5 = ["שהיה", "אוכל", "ארבע", "סאה", "גוזלות"]) ∧
    (glutton 4 = true ∧ glutton 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCriesOfTheCourtyard
