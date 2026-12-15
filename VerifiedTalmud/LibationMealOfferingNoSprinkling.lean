import VerifiedTalmud.Catalog
/-! 79a:7–8. The first flag marks that flesh or fat of the offering is left, the second that only its libation meal-offering is left. Rav Pappa says it is the libation meal-offering: one might think it counts as the offering itself, so the mishna teaches that it does not allow sprinkling. The flags are as before. Rabbi Yoḥanan derives it in Rabbi Yishmael’s name, and some trace it to Rabbi Yehoshua ben Ḥananya, from “and he shall burn the fat”; all three are named. -/
namespace Talmud.LibationMealOfferingNoSprinkling
open Catalog

def paragraph7 : List String := ["מנחה", "מאי", "עבידתה", "אמר", "רב", "פפא", "מנחת", "נסכים", "סלקא", "דעתך", "אמינא", "כיון", "דקא", "אתיא", "מכח", "זבח", "כגופיה", "דזבח", "דמי", "קמ\"ל"]
def paragraph8 : List String := ["חלב", "מנא", "לן", "אמר", "ר'", "יוחנן", "משום", "ר'", "ישמעאל", "ומטו", "בה", "משום", "רבי", "יהושע", "בן", "חנניה", "דאמר", "קרא", "(ויקרא", "יז,", "ו)", "והקטיר", "החלב", "לריח", "ניחוח", "לה'", "חלב", "אע\"פ", "שאין", "בשר"]

def words : List String := paragraph7 ++ paragraph8
abbrev sprinkleBlood (fleshOrFatLeft onlyLibationMeal : Bool) : Bool := fleshOrFatLeft

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 3 = ["משום", "ר'", "ישמעאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 31).take 5 = ["משום", "רבי", "יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 5 = ["מנחת", "נסכים", "סלקא", "דעתך", "אמינא"]) ∧
    (sprinkleBlood false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 41).take 3 = ["והקטיר", "החלב", "לריח"]) ∧
    (sprinkleBlood true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LibationMealOfferingNoSprinkling
