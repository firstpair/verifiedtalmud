import VerifiedTalmud.Catalog
/-! 36a:8–9. The flags say the food is barley flour or a raw gourd. The question infers from Shmuel that only these two receive “by Whose word,” so wheat flour would receive “fruit of the ground.” The answer extends “by Whose word” to wheat flour too, so for wheat flour the blessing is “by Whose word” whether or not the food is also barley flour. -/
namespace Talmud.BarleyFlourAndWheatFlourBlessing
open Catalog

def paragraph8 : List String := ["וכי", "אית", "ליה", "עלויא", "אחרינא", "לא", "מברכינן", "עליה", "בורא", "פרי", "האדמה", "אלא", "שהכל", "והא\"ר", "זירא", "אמר", "רב", "מתנא", "אמר", "שמואל", "אקרא", "חייא", "וקמחא", "דשערי", "מברכינן", "עלייהו", "שהכל", "נהיה", "בדברו", "מאי", "לאו", "דחיטי", "בורא", "פרי", "האדמה"]
def paragraph9 : List String := ["לא", "דחיטי", "נמי", "שהכל", "נהיה", "בדברו"]

def words : List String := paragraph8 ++ paragraph9
abbrev shehakolInferred (barleyFlour rawGourd : Bool) : Bool := barleyFlour || rawGourd
abbrev shehakolFinal (barleyFlour wheatFlour : Bool) : Bool := barleyFlour || wheatFlour

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 13).take 3 = ["והא\"ר", "זירא", "אמר"]) else
  if p = «rav-matenah» then decide ((words.drop 16).take 3 = ["רב", "מתנא", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 3 = ["אמר", "שמואל", "אקרא"]) else
  false

theorem textualCase (b g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 9 = ["אקרא", "חייא", "וקמחא", "דשערי", "מברכינן", "עלייהו", "שהכל", "נהיה", "בדברו"]) ∧
    (shehakolInferred b g = false ↔ b = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence (b w : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 35).take 6 = ["לא", "דחיטי", "נמי", "שהכל", "נהיה", "בדברו"]) ∧
    (shehakolFinal b true = true ∧ shehakolFinal false w = w) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.BarleyFlourAndWheatFlourBlessing
