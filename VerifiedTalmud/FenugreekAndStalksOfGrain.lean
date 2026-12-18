import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13a:7–8. The first flag marks that the mishna follows Rabbi, the second stalks of grain; Rabbi already treats stalks as untithed, so the mishna should have taught that and not fenugreek. The first flag marks that view, the second other legumes; on that view the mishna would teach other legumes, and fenugreek all the more. -/
namespace Talmud.FenugreekAndStalksOfGrain
open Catalog

def paragraph7 : List String := ["לא", "רבי", "היא", "אי", "רבי", "היא", "מאי", "איריא", "תלתן", "אפי'", "שבלין", "נמי"]
def paragraph8 : List String := ["אלא", "מאי", "רבי", "יוסי", "בר'", "יהודה", "לשמעינן", "שאר", "מיני", "קטניות", "וכ\"ש", "תלתן"]

def words : List String := paragraph7 ++ paragraph8
abbrev stalksUntithed (followsRabbi stalks : Bool) := followsRabbi && stalks
abbrev teachesLegumes (followsYoseBarYehuda legumes : Bool) := followsYoseBarYehuda && legumes

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["לא", "רבי", "היא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 14).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((paragraph8.drop 3).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 3).take 9 = ["אי", "רבי", "היא", "מאי", "איריא", "תלתן", "אפי'", "שבלין", "נמי"]) ∧
    (stalksUntithed true s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 4 = ["לשמעינן", "שאר", "מיני", "קטניות"]) ∧
    (teachesLegumes true l = l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FenugreekAndStalksOfGrain
