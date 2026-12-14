import VerifiedTalmud.Catalog
/-! 84b:16–19. The flags mark that the act is constructive and that a wound is made. A wound made while extracting a thorn is destructive, so it is no capital transgression. The flags mark Rabbi Shimon’s view (ר׳ שמעון of the baraita, Rabbi Shimon bar Yoḥai) and a benefit from the wound. Only on his view is the wounding liable. -/
namespace Talmud.NeedleForAThorn
open Catalog

def paragraph16 : List String := ["והדתנן", "מחט", "של", "יד", "ליטול", "בה", "את", "הקוץ", "ליחוש", "דילמא", "חביל", "והויא", "לה", "שגגת", "סקילה"]
def paragraph17 : List String := ["התם", "מקלקל", "הוא"]
def paragraph18 : List String := ["הניחא", "למאן", "דאמר", "מקלקל", "פטור", "אלא", "למ\"ד", "חייב", "מאי", "איכא", "למימר"]
def paragraph19 : List String := ["מאן", "שמעת", "ליה", "דאמר", "מקלקל", "בחבורה", "חייב", "ר'", "שמעון", "היא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev liableWound (constructive wounded : Bool) : Bool := constructive && wounded
abbrev liableByView (shimonView benefit : Bool) : Bool := shimonView && benefit

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 3 = ["ר'", "שמעון", "היא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 3 = ["התם", "מקלקל", "הוא"]) ∧
    (liableWound false w = false ∧ liableWound true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 4 = ["דאמר", "מקלקל", "בחבורה", "חייב"]) ∧
    (liableByView false b = false ∧ liableByView true true = true ∧ liableByView true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NeedleForAThorn
