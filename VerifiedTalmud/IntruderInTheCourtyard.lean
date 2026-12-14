import VerifiedTalmud.Catalog
/-! 48a:17–18. The first flag marks entry without permission, the second that he injured the homeowner or the homeowner was injured on him. The first flag marks that the homeowner knew he was there, the second that he injured him; he may remove him but not injure him. -/
namespace Talmud.IntruderInTheCourtyard
open Catalog

def paragraph17 : List String := ["ואמר", "רבא", "נכנס", "לחצר", "בעל", "הבית", "שלא", "ברשות", "והזיק", "את", "בעל", "הבית", "או", "בעל", "הבית", "הוזק", "בו", "חייב", "הזיקו", "בעל", "הבית", "פטור"]
def paragraph18 : List String := ["א\"ר", "פפא", "לא", "אמרן", "אלא", "דלא", "הוה", "ידע", "ביה", "אבל", "הוה", "ידע", "ביה", "הזיקו", "בעל", "הבית", "חייב", "מ\"ט", "משום", "דאמר", "ליה", "נהי", "דאית", "לך", "רשותא", "לאפוקי", "לאזוקי", "לית", "לך", "רשותא"]

def words : List String := paragraph17 ++ paragraph18
abbrev intruderLiable (withoutPermission caused : Bool) := withoutPermission && caused
abbrev ownerLiable (knewOfHim injuredHim : Bool) := knewOfHim && injuredHim

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 22).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 10 = ["נכנס", "לחצר", "בעל", "הבית", "שלא", "ברשות", "והזיק", "את", "בעל", "הבית"]) ∧
    (intruderLiable true true = true ∧ intruderLiable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 7 = ["לא", "אמרן", "אלא", "דלא", "הוה", "ידע", "ביה"]) ∧
    (ownerLiable true true = true ∧ ownerLiable false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IntruderInTheCourtyard
