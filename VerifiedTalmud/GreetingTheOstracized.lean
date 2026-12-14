import VerifiedTalmud.Catalog
/-! 15a:10–11. The flags mark a mourner and one who is ostracized. A mourner is forbidden to greet whatever the other flag. Rav Yosef reads the baraita about those rebuked by Heaven as showing that the ostracized do not greet; Abaye answers that one ostracized by Heaven may be stricter, so the inference is only Rav Yosef’s. -/
namespace Talmud.GreetingTheOstracized
open Catalog

def paragraph10 : List String := ["אבל", "אסור", "בשאילת", "שלום", "דקאמר", "ליה", "רחמנא", "ליחזקאל", "(יחזקאל", "כד,", "יז)", "האנק", "דום"]
def paragraph11 : List String := ["מנודה", "מהו", "בשאילת", "שלום", "אמר", "רב", "יוסף", "ת\"ש", "ובשאילת", "שלום", "שבין", "אדם", "לחברו", "כבני", "אדם", "הנזופין", "למקום", "א\"ל", "אביי", "דלמא", "מנודה", "לשמים", "שאני", "דחמיר"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayGreet (mourner ostracized : Bool) := !mourner && !ostracized

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 31).take 2 = ["אביי", "דלמא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אבל", "אסור", "בשאילת", "שלום"]) ∧
    (mayGreet true o = false ∧ mayGreet false false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 4 = ["כבני", "אדם", "הנזופין", "למקום"]) ∧
    (mayGreet m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GreetingTheOstracized
