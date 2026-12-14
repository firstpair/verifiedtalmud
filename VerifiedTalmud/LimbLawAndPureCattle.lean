import VerifiedTalmud.Catalog
/-! 102a:10–11. Three possible reporters and two possible sources, Rav Ḥisda or Rav Yosef. Rabba bar Shimi, the third reporter, is not linked. The flags mark animals of the herd and of the flock. Rabbi Meir appears only as an abbreviation and is not named. -/
namespace Talmud.LimbLawAndPureCattle
open Catalog

def paragraph10 : List String := ["אמר", "רבה", "בר", "שמואל", "אמר", "רב", "חסדא", "ואיתימא", "רב", "יוסף", "ואמרי", "לה", "אמר", "רבה", "בר", "שילא", "אמר", "רב", "חסדא", "ואיתימא", "רב", "יוסף", "ואמרי", "לה", "רבה", "בר", "שימי", "אמר", "רב", "חסדא", "ואיתימא", "רב", "יוסף", "מאי", "טעמא", "דר\"מ"]
def paragraph11 : List String := ["אמר", "קרא", "(דברים", "יב,", "כא)", "וזבחת", "מבקרך", "ומצאנך"]

def words : List String := paragraph10 ++ paragraph11
abbrev limbLaw (herd flock : Bool) := herd || flock

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 1).take 3 = ["רבה", "בר", "שמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 2 = ["רב", "יוסף"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 13).take 3 = ["רבה", "בר", "שילא"]) else
  false

theorem textualCase (r s : Nat) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 22).take 5 = ["ואמרי", "לה", "רבה", "בר", "שימי"]) ∧
    (r = 3 → s = 2 → r * s = 6) := by
  refine ⟨by decide, ?_⟩
  intro h k; subst h; subst k; rfl

theorem consequence (h f : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 41).take 3 = ["וזבחת", "מבקרך", "ומצאנך"]) ∧
    (limbLaw h f = false ↔ h = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.LimbLawAndPureCattle
