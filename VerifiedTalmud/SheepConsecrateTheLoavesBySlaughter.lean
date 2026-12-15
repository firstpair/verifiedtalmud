import VerifiedTalmud.Catalog
/-! 47a:6. The first flag marks the word order zevaḥ before ya’aseh, the second slaughter, the third sprinkling. Had the verse read “a sacrifice he shall offer”, the loaves would be consecrated only after slaughter and sprinkling. The view defended is Rabbi’s (Rabbi Yehuda HaNasi). The flags are as before. The verse reads “he shall offer … for a sacrifice”, read as: by what means does he offer it? By slaughter, so slaughter alone consecrates the loaves. -/
namespace Talmud.SheepConsecrateTheLoavesBySlaughter
open Catalog

def words : List String := ["ורבי", "נמי", "הכתיב", "יעשה", "אי", "כתיב", "זבח", "יעשה", "כדקאמרת", "השתא", "דכתיב", "יעשה", "זבח", "במה", "יעשה", "בזביחה"]

abbrev consecrates (zevachFirst slaughtered sprinkled : Bool) : Bool := if zevachFirst then slaughtered && sprinkled else slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["אי", "כתיב", "זבח", "יעשה", "כדקאמרת"]) ∧
    (consecrates true true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 5 = ["יעשה", "זבח", "במה", "יעשה", "בזביחה"]) ∧
    (consecrates false t s = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.SheepConsecrateTheLoavesBySlaughter
