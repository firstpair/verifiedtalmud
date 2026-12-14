import VerifiedTalmud.Catalog
/-! 44b:11–12. The flags record where the priest stands and where the intended act is done. The model keeps matching location as the condition left after the two exclusions in the elaboration. The elaboration gives one example for each direction of mismatch. -/
namespace Talmud.IntentAcrossLocations
open Catalog

def paragraph11 : List String := ["תניא", "ר'", "אלעזר", "אומר", "משום", "רבי", "יוסי", "הגלילי", "פיגל", "בדבר", "הנעשה", "בחוץ", "פיגל", "בדבר", "הנעשה", "בפנים", "לא", "פיגל"]
def paragraph12 : List String := ["כיצד", "היה", "עומד", "בחוץ", "ואמר", "הריני", "שוחט", "להזות", "מדמו", "למחר", "לא", "פיגל", "שמחשבה", "בחוץ", "בדבר", "הנעשה", "בפנים", "לא", "פיגל", "היה", "עומד", "בפנים", "ואמר", "הריני", "מזה", "על", "מנת", "להקטיר", "אימורים", "ולשפוך", "שירים", "למחר", "לא", "פיגל", "שמחשבה", "בפנים", "בדבר", "הנעשה", "בחוץ"]

def words : List String := paragraph11 ++ paragraph12
abbrev piggul (standsInside actInside : Bool) := standsInside == actInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 6).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 8).take 10 = ["פיגל", "בדבר", "הנעשה", "בחוץ", "פיגל", "בדבר", "הנעשה", "בפנים", "לא", "פיגל"]) ∧
    (piggul a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 30).take 7 = ["שמחשבה", "בחוץ", "בדבר", "הנעשה", "בפנים", "לא", "פיגל"]) ∧
    (piggul false true = false ∧ piggul true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntentAcrossLocations
