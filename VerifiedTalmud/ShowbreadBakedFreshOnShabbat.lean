import VerifiedTalmud.Catalog
/-! 50b:20–22. The first flag marks the requirement that it be baked nicely, which baking the day before would spoil; the second a way to keep it fresh, as Rav Yosef objects that it could be soaked in vegetables. The first flag marks an offering called “continual,” the second Shabbat; what is continual is offered even on Shabbat. -/
namespace Talmud.ShowbreadBakedFreshOnShabbat
open Catalog

def paragraph20 : List String := ["מנא", "ה\"מ", "אמר", "רב", "הונא", "תופיני", "תאפינה", "נאה", "ואי", "אפי", "לה", "מאתמול", "אינשפה", "לה", "מתקיף", "לה", "רב", "יוסף", "אימא", "דכביש", "ליה", "בירקא"]
def paragraph21 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "תעשה", "ואפילו", "בשבת", "תעשה", "ואפילו", "בטומאה"]
def paragraph22 : List String := ["אביי", "אמר", "אמר", "קרא", "(ויקרא", "ו,", "יג)", "סלת", "מנחה", "תמיד"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev bakedOnShabbat (needsFreshness keptOtherwise : Bool) := needsFreshness && !keptOtherwise
abbrev offeredOnShabbat (isTamid shabbat : Bool) := isTamid || !shabbat

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 16).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 32).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["ואי", "אפי", "לה", "מאתמול", "אינשפה", "לה"]) ∧
    (bakedOnShabbat true false = true ∧ bakedOnShabbat true true = false ∧ bakedOnShabbat false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 39).take 3 = ["סלת", "מנחה", "תמיד"]) ∧
    (offeredOnShabbat true s = true ∧ offeredOnShabbat false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShowbreadBakedFreshOnShabbat
