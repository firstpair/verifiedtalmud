import VerifiedTalmud.Catalog
/-! 66b:18–19. The flags mark that they were foreigners and that the name Babylonian was hated. Rabbi Yehuda’s baraita says the same, to Rabbi Yosei’s satisfaction. The flags mark that the goat lingers and that the generation’s sins are many. They urged it to hurry away. -/
namespace Talmud.HurryingTheScapegoatAway
open Catalog

def paragraph18 : List String := ["וכבש", "עשו", "לו", "כו'", "אמר", "רבה", "בר", "בר", "חנה", "לא", "בבליים", "היו", "אלא", "אלכסנדריים", "היו", "ומתוך", "ששונאים", "את", "הבבליים", "היו", "קורין", "אותן", "על", "שמן", "תניא", "רבי", "יהודה", "אומר", "לא", "בבליים", "היו", "אלא", "אלכסנדריים", "היו", "אמר", "לו", "רבי", "יוסי", "תנוח", "דעתך", "שהנחת", "את", "דעתי"]
def paragraph19 : List String := ["טול", "וצא", "תנא", "מה", "שהי", "צפירא", "דין", "וחובי", "דרא", "סגיאין"]

def words : List String := paragraph18 ++ paragraph19
abbrev calledBabylonian (foreigner hatedName : Bool) : Bool := foreigner && hatedName
abbrev hurry (goatLingers manySins : Bool) : Bool := goatLingers && manySins

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 34).take 4 = ["אמר", "לו", "רבי", "יוסי"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 6 = ["ומתוך", "ששונאים", "את", "הבבליים", "היו", "קורין"]) ∧
    (calledBabylonian f h = true ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (l m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 46).take 6 = ["מה", "שהי", "צפירא", "דין", "וחובי", "דרא"]) ∧
    (hurry l m = true ↔ l = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

end Talmud.HurryingTheScapegoatAway
